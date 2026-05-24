// p5.js のインスタンスモードでスケッチを生成し、id="gs3" の要素に接続する。
new p5(function(p) {

  // カラー記法ヘルパー：rgb(r, g, b) で [r, g, b] 配列を返す。
  // パレット定義を CSS の rgb() 記法と同じ見た目で書けるようにする。
  const rgb = (r, g, b) => [r, g, b];

  // ── キャンバスサイズ ─────────────────────────────────────────────
  const CANVAS_W = 590;   // 出力規格の幅（px）
  const CANVAS_H = 874;   // 出力規格の高さ（px）

  // ── 透視投影の視点中心（0〜1 の正規化座標）─────────────────────
  // 0.5, 0.5 で正中央。Y を少し下にずらして構図を上寄りにする。
  const CAM_X_NORM = 0.50;
  const CAM_Y_NORM = 0.52;

  // 焦点距離：値が大きいほど近大遠小の透視感が強くなる。
  const FOCAL = 720;

  // 種類ごとの鯉の数（3 種 × 20 匹 = 60 匹）。
  const KOI_PER_TYPE = 20;

  // Chaikin 平滑化の反復回数：Voronoi 多角形の角を丸めて石材らしくする。
  const CHAIKIN_ITERS = 2;

  // ランダムで白石にするセルの割合（10%）と不透明度。
  const WHITE_STONE_RATIO = 0.10;
  const WHITE_STONE_ALPHA = 255;

  // スリットスキャングリッチのスリット幅と最大ずらし量。
  const SLIT_W = 4;       // 各スリットのピクセル幅
  const GLITCH_AMT = 7;   // 垂直方向の最大ずらしピクセル数

  // Voronoi 参照マップの間引き幅：MAP_STEP px ごとに最近傍サイトを記録し、
  // 全ピクセル逐次探索のコストを削減する。
  const MAP_STEP = 5;

  // 右側プレビューキャンバスのサイズ（メインキャンバスと同じ）。
  const PREVIEW_W = CANVAS_W;
  const PREVIEW_H = CANVAS_H;

  // ── カラーパレット ───────────────────────────────────────────────
  const RGB = {
    background: rgb(115, 220, 249),  // 背景色：白
    grout:      rgb(255, 255, 255),  // 目地線の色：白
    // 鯉のポスタライズに使う 4 色パレット（赤・オレンジ・黄・白）。
    koiPalette: [
      rgb(255, 135, 23),
      rgb(255,   0,   0),
      rgb(255, 205,   0),
      rgb(255, 255, 255),
    ],
    // 輝度に応じてパレット色を選ぶしきい値（0〜255）。
    koiThresholds: [72, 132, 198],
  };

  // ── 画像データ ───────────────────────────────────────────────────
  let koiImg = [];         // 読み込んだ元の鯉 PNG（3 種）
  let koiPosterized = [];  // 左側キャンバス用：元の PNG をそのまま使用
  let koiDotPreview = [];  // 右側プレビュー用：4 色フラットポスタライズ版

  // ── シーン状態 ───────────────────────────────────────────────────
  let sceneItems = [];    // 全鯉オブジェクトの配列（位置・サイズ・角度など）
  let sceneSeed  = 1;     // 鯉の配置を制御する乱数シード
  let glitchSeed = 2;     // スリットずらし量を制御する乱数シード
  let voronoiSeed = 3;    // 石材紋様を制御する乱数シード
  let voroData = null;    // Voronoi 計算結果のキャッシュ
  let lastDensity = -1;   // 前回計算時の石材密度。変化があれば再計算する。

  // ── UI 要素の参照 ────────────────────────────────────────────────
  let slDepth;       // Z 軸景深スライダー
  let slXY;          // XY 散布スライダー
  let slRefract;     // 屈折強度スライダー
  let slStoneSize;   // 石材サイズスライダー
  let slStoneShape;  // 石材形状（シード）スライダー
  let btnSave;            // 左側キャンバス保存ボタン
  let btnSavePreview;     // 右側プレビュー保存ボタン
  let vDepth;        // 景深の数値表示
  let vXY;           // 散布の数値表示
  let vRefract;      // 屈折の数値表示
  let vStoneSize;    // 石材サイズの数値表示
  let vStoneShape;   // 石材形状の数値表示
  let previewCanvas = null;  // 右側プレビュー用のネイティブ <canvas> 要素
  let previewCtx = null;     // 右側プレビューの 2D 描画コンテキスト

  // ── ユーティリティ ───────────────────────────────────────────────

  // pixelDensity=1 のオフスクリーン描画バッファを生成する。
  // 1 倍固定にすることで loadPixels/updatePixels の座標が一致する。
  function makeG(w, h) {
    const g = p.createGraphics(w, h);
    g.pixelDensity(1);
    return g;
  }

  // 鯉の正規化 3D 座標をキャンバスのピクセル座標へ投影する。
  // spread=0 で全匹が視点中心に集まり、spread=1 で完全に広がる。
  // baseSize をキャンバス短辺に連動させることで、高解像度出力でも視覚サイズが変わらない。
  function project(item, spread, depthMax, w, h) {
    const z = FOCAL * 0.35 + item.zNorm * depthMax;  // Z 深度を計算
    const camX = w * CAM_X_NORM;  // 視点中心 X（ピクセル）
    const camY = h * CAM_Y_NORM;  // 視点中心 Y（ピクセル）
    // spread で視点中心と実際の座標の間を線形補間
    const x = p.lerp(camX, item.xNorm * w, spread);
    const y = p.lerp(camY, item.yNorm * h, spread);
    // 遠近縮小：z が大きいほど魚は小さく描かれる
    const baseSize = Math.min(w, h) * 0.50;
    const scale = p.constrain(baseSize * FOCAL / z * item.scale, 6, Math.min(w, h) * 0.68);
    return { x, y, z, scale };
  }

  // 背景レイヤーを白一色で塗りつぶす。
  function drawBackground(g, w, h) {
    g.noStroke();
    g.fill(...RGB.background);
    g.rect(0, 0, w, h);
  }

  // 投影座標に鯉を 1 匹描画する。
  // アスペクト比（ar）を保持し、item.flip に応じて水平反転する。
  function drawKoi(g, item, proj, imgSet) {
    const img = (imgSet && imgSet[item.type]) || koiImg[item.type];
    if (!img) return;
    const ar = img.width / img.height;  // 元の縦横比を維持
    g.push();
    g.translate(proj.x, proj.y);
    g.rotate(item.spin);
    g.scale(item.flip, 1);  // flip=-1 のとき水平ミラー
    g.tint(255, item.alpha);
    g.imageMode(p.CENTER);
    g.image(img, 0, 0, proj.scale * ar, proj.scale);
    g.pop();
    g.noTint();
  }

  // 鯉 PNG の各ピクセルを輝度で 4 色に量子化する（右側プレビュー用）。
  // 形状は変えずピクセル色のみを置き換えるため、輪郭は滑らかなまま。
  function posterizeKoiFlat(src) {
    const dst = makeG(src.width, src.height);
    src.loadPixels();
    dst.loadPixels();
    const sp = src.pixels;
    const dp = dst.pixels;
    const palette = RGB.koiPalette;
    const thresholds = RGB.koiThresholds;

    for (let i = 0; i < sp.length; i += 4) {
      const a = sp[i + 3];
      // ほぼ透明なピクセル（魚形の外側）はそのまま透明にする
      if (a < 8) {
        dp[i] = 0; dp[i + 1] = 0; dp[i + 2] = 0; dp[i + 3] = 0;
        continue;
      }
      // BT.601 加重係数で輝度を計算し、パレット色を決定する
      const luminance = 0.299 * sp[i] + 0.587 * sp[i + 1] + 0.114 * sp[i + 2];
      let ci = 0;
      if (luminance < thresholds[0]) ci = 0;
      else if (luminance < thresholds[1]) ci = 1;
      else if (luminance < thresholds[2]) ci = 2;
      else ci = 3;
      dp[i]     = palette[ci][0];
      dp[i + 1] = palette[ci][1];
      dp[i + 2] = palette[ci][2];
      dp[i + 3] = a;
    }
    dst.updatePixels();
    return dst;
  }

  // シーン内の全鯉オブジェクトを生成する。座標は 0〜1 の正規化値。
  // 一様分布にガウス擾乱を加えることで、自然な群れのばらつきを表現する。
  function buildSceneItems() {
    p.randomSeed(sceneSeed);
    sceneItems = [];
    for (let type = 0; type < 3; type++) {       // 鯉 3 種
      for (let i = 0; i < KOI_PER_TYPE; i++) {   // 各 20 匹
        // X/Y はキャンバス外（-0.9〜1.9）まで許可し、魚が画面から泳ぎ出す演出を加える
        const xNorm = p.constrain(p.random(-0.38, 1.38) + p.randomGaussian(0, 0.14), -0.9, 1.9);
        const yNorm = p.constrain(p.random(-0.38, 1.38) + p.randomGaussian(0, 0.14), -0.9, 1.9);
        // Z は手前寄り（0=最手前・1=最奥）で、画面に奥行き感を与える
        const zNorm = p.constrain(p.random() * 0.7 + p.random() * 0.3 + p.randomGaussian(0, 0.08), 0, 1);
        sceneItems.push({
          kind: 'koi',
          type,
          xNorm,
          yNorm,
          zNorm,
          spin:  p.random(p.TWO_PI) + p.randomGaussian(0, 0.18),  // ランダムな回転角
          flip:  p.random() < 0.5 ? 1 : -1,                       // 50% で水平反転
          scale: p.random(1.02, 1.36),                             // 個体サイズの小さなばらつき
          alpha: p.random(185, 255),                               // 半透明で水中の霞を表現
        });
      }
    }
  }

  // glitchSeed に基づいて各スリットの垂直ずらし量を生成する。
  // 毎回同じ結果になるため、画面がちらつかない。
  function buildGlitchShifts(w, amount, slitW) {
    p.randomSeed(glitchSeed);
    const shifts = [];
    for (let x = 0; x < w; x += slitW) {
      // 各スリットを 0〜amount ピクセルの範囲でランダムに上下にずらす
      shifts.push(p.floor(p.random(-amount, amount + 1)));
    }
    return shifts;
  }

  // ブルートフォースで (x, y) に最も近い Voronoi サイトのインデックスを返す。
  function nearestSite(x, y, sites) {
    let best = 0;
    let bestD = Infinity;
    for (let i = 0; i < sites.length; i++) {
      const dx = x - sites[i].x;
      const dy = y - sites[i].y;
      const d = dx * dx + dy * dy;  // 平方距離で比較し、平方根を省略する
      if (d < bestD) {
        bestD = d;
        best = i;
      }
    }
    return best;
  }

  // Chaikin コーナーカット法：各辺を 1/4 と 3/4 の 2 頂点に置き換え、
  // 繰り返すことで多角形の角が丸くなり、研磨された石材の縁を模倣する。
  function chaikin(points, iters) {
    let pts = points.slice();
    for (let it = 0; it < iters; it++) {
      const next = [];
      for (let i = 0; i < pts.length; i++) {
        const a = pts[i];
        const b = pts[(i + 1) % pts.length];
        next.push({ x: p.lerp(a.x, b.x, 0.25), y: p.lerp(a.y, b.y, 0.25) });
        next.push({ x: p.lerp(a.x, b.x, 0.75), y: p.lerp(a.y, b.y, 0.75) });
      }
      pts = next;
    }
    return pts;
  }

  // Voronoi 図を計算し、石材紋様に必要な全データを返す。
  // 戻り値：サイト座標・屈折方向ベクトル・参照マップ・平滑化多角形・白石マスク。
  function computeVoronoi(w, h, density) {
    p.randomSeed(voronoiSeed);
    const spacing = Math.max(10, density);  // サイト間隔 = 石材サイズ
    const sites = [];    // Voronoi サイト座標
    const offsets = [];  // 各石塊の屈折方向（単位ベクトル）

    // 六角格子（0.88 ≈ √3/2）でサイトを配置し、ランダムオフセットで不規則性を加える
    for (let y = -spacing; y < h + spacing; y += spacing * 0.88) {
      for (let x = -spacing; x < w + spacing; x += spacing * 0.88) {
        sites.push({
          x: x + p.random(-spacing * 0.4, spacing * 0.4),
          y: y + p.random(-spacing * 0.4, spacing * 0.4),
        });
        // 各石塊に固有の屈折方向をランダムに割り当てる
        const a = p.random(p.TWO_PI);
        offsets.push({ x: Math.cos(a), y: Math.sin(a) });
      }
    }

    // 低解像度参照マップ（MAP_STEP px ごとに 1 格）を構築する。
    // 屈折処理で毎ピクセル最近傍を探索する代わりにこのテーブルを参照し、
    // 計算コストを大幅に削減する。
    const vW = Math.ceil(w / MAP_STEP);
    const vH = Math.ceil(h / MAP_STEP);
    const vMap = new Int32Array(vW * vH);
    for (let py = 0; py < vH; py++) {
      for (let px = 0; px < vW; px++) {
        vMap[py * vW + px] = nearestSite(px * MAP_STEP, py * MAP_STEP, sites);
      }
    }

    // 二分探索で各 Voronoi 多角形の境界頂点を求める。
    // サイト中心から 20 本の射線を放ち、「まだこのセルに属する」最遠距離を二分法で逼近する。
    const polys = [];
    const whiteMask = [];
    const rays = 20;
    const maxR = Math.max(w, h);

    for (let si = 0; si < sites.length; si++) {
      const s = sites[si];
      const pts = [];
      for (let ri = 0; ri < rays; ri++) {
        const ang = (p.TWO_PI / rays) * ri;
        let lo = 0;
        let hi = maxR;
        // 8 回二分で精度 maxR / 2^8 を確保する
        for (let it = 0; it < 8; it++) {
          const mid = (lo + hi) * 0.5;
          const qx = s.x + Math.cos(ang) * mid;
          const qy = s.y + Math.sin(ang) * mid;
          if (nearestSite(qx, qy, sites) === si) lo = mid;
          else hi = mid;
        }
        pts.push({ x: s.x + Math.cos(ang) * lo, y: s.y + Math.sin(ang) * lo });
      }
      polys.push(chaikin(pts, CHAIKIN_ITERS));        // 境界を平滑化
      whiteMask.push(p.random() < WHITE_STONE_RATIO); // 白石かどうかを決定
    }

    return { sites, offsets, vMap, vW, vH, polys, whiteMask };
  }

  // 全鯉を Z 深度の遠い順に並べてから描画する（ペインターアルゴリズム）。
  function drawSceneLayer(g, w, h, spread, depthMax, imgSet) {
    drawBackground(g, w, h);
    const items = sceneItems.slice().sort((a, b) => b.zNorm - a.zNorm);  // 遠い方を先に描く
    for (const item of items) {
      const proj = project(item, spread, depthMax, w, h);
      drawKoi(g, item, proj, imgSet);
    }
  }

  // スリットスキャングリッチ：画面を slitW 幅の縦帯に分割し、
  // 各帯を個別に上下にスクロールさせることでデジタルノイズ感を生む。
  function applyGlitch(src, dst, shifts, slitW, w, h) {
    src.loadPixels();
    dst.loadPixels();
    const sp = src.pixels;
    const dp = dst.pixels;
    let si = 0;
    for (let x = 0; x < w; x += slitW, si++) {
      const shift = shifts[si] || 0;
      const x1 = Math.min(x + slitW, w);
      for (let sx = x; sx < x1; sx++) {
        for (let sy = 0; sy < h; sy++) {
          // ずらし量が境界を超えた場合、反対側から環状に折り返す
          const srcY = ((sy - shift) % h + h) % h;
          const d = (sy * w + sx) * 4;
          const s = (srcY * w + sx) * 4;
          dp[d]     = sp[s];
          dp[d + 1] = sp[s + 1];
          dp[d + 2] = sp[s + 2];
          dp[d + 3] = sp[s + 3];
        }
      }
    }
    dst.updatePixels();
  }

  // 石材屈折エフェクト：参照マップで各ピクセルが属する石塊の方向ベクトルを取得し、
  // サンプリング座標を strength ピクセル分ずらすことで、すりガラス越しの屈折を模倣する。
  function applyRefraction(src, dst, strength, voro, w, h) {
    src.loadPixels();
    dst.loadPixels();
    const sp = src.pixels;
    const dp = dst.pixels;
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        // 低解像度マップからこのピクセルが属する石塊インデックスを取得
        const vx = p.constrain(p.floor(x / MAP_STEP), 0, voro.vW - 1);
        const vy = p.constrain(p.floor(y / MAP_STEP), 0, voro.vH - 1);
        const ci = voro.vMap[vy * voro.vW + vx];
        const o = voro.offsets[ci];  // その石塊の屈折方向
        // サンプリング点を屈折方向へずらし、キャンバス範囲内に収める
        const sx = p.constrain(x + p.floor(o.x * strength), 0, w - 1);
        const sy = p.constrain(y + p.floor(o.y * strength), 0, h - 1);
        const d = (y * w + x) * 4;
        const s = (sy * w + sx) * 4;
        dp[d]     = sp[s];
        dp[d + 1] = sp[s + 1];
        dp[d + 2] = sp[s + 2];
        dp[d + 3] = 255;  // 出力は完全不透明
      }
    }
    dst.updatePixels();
  }

  // Voronoi セルの境界を目地線として描く。
  function drawGrout(g, voro, grout) {
    if (grout <= 0) return;
    g.noFill();
    g.stroke(...RGB.grout);
    g.strokeWeight(grout);
    for (const poly of voro.polys) {
      if (!poly || poly.length < 3) continue;
      g.beginShape();
      for (const p2 of poly) g.vertex(p2.x, p2.y);
      g.endShape(p.CLOSE);
    }
  }

  // whiteMask が true のセルを白く塗り、石材の素材感のバリエーションを加える。
  function drawWhiteStones(g, voro) {
    if (!voro.whiteMask) return;
    g.noStroke();
    g.fill(255, 255, 255, WHITE_STONE_ALPHA);
    for (let i = 0; i < voro.polys.length; i++) {
      if (!voro.whiteMask[i]) continue;
      const poly = voro.polys[i];
      if (!poly || poly.length < 3) continue;
      g.beginShape();
      for (const p2 of poly) g.vertex(p2.x, p2.y);
      g.endShape(p.CLOSE);
    }
  }

  // 右側プレビューキャンバスを描画する（4 色ポスタライズ版の鯉を使用）。
  // voroData と settings は左側と共有し、魚の画像バージョンのみ異なる。
  function drawPreview(settings) {
    if (!previewCanvas || !previewCtx) return;
    const previewFrame = renderFrame(CANVAS_W, CANVAS_H, {
      ...settings,
      voro: voroData,
      imgSet: koiDotPreview,  // 右側はポスタライズ版を使用
    });

    previewCtx.clearRect(0, 0, PREVIEW_W, PREVIEW_H);
    const srcCanvas = previewFrame.output.canvas || previewFrame.output.elt;
    if (srcCanvas) {
      previewCtx.drawImage(srcCanvas, 0, 0, PREVIEW_W, PREVIEW_H);
      // 視覚的な境界として白枠を描く
      previewCtx.strokeStyle = 'rgb(255 255 255)';
      previewCtx.lineWidth = 2;
      previewCtx.strokeRect(1, 1, PREVIEW_W - 2, PREVIEW_H - 2);
    }
    previewFrame.output.remove();
  }

  // 霞レイヤーのプレースホルダー（現在は未使用。将来の拡張用に残す）。
  function drawHaze(g, w, h) {
    g.clear();
  }

  // コアレンダリングパイプライン：以下の 4 ステップを順に実行して最終画面を合成する。
  // ステップ 1：drawSceneLayer  — 鯉シーンを描画
  // ステップ 2：applyGlitch     — スリットスキャングリッチを適用
  // ステップ 3：applyRefraction — 石材屈折エフェクトを適用
  // ステップ 4：drawWhiteStones + drawGrout — 石材の外観を重ねる
  function renderFrame(w, h, opts) {
    const scene  = makeG(w, h);   // 鯉シーンのオフスクリーンバッファ
    const glitch = makeG(w, h);   // グリッチ処理後のバッファ
    const output = makeG(w, h);   // 最終出力バッファ
    // scale に比例してスリット幅とずらし量を拡大し、高解像度出力でも見た目を一致させる
    const slitW  = Math.max(2, Math.round(SLIT_W * opts.scale));
    const shifts = buildGlitchShifts(w, Math.max(1, Math.round(GLITCH_AMT * opts.scale)), slitW);
    const voro   = opts.voro || computeVoronoi(w, h, opts.density);

    drawSceneLayer(scene, w, h, opts.spread, opts.depthMax, opts.imgSet || koiPosterized);
    applyGlitch(scene, glitch, shifts, slitW, w, h);
    applyRefraction(glitch, output, opts.refraction, voro, w, h);
    drawWhiteStones(output, voro);
    drawGrout(output, voro, opts.grout);

    scene.remove();   // オフスクリーンバッファのメモリを解放
    glitch.remove();
    return { output, voro };
  }

  // 石材サイズ（密度）が変わった場合のみ Voronoi を再計算し、無駄な処理を省く。
  function updateVoroIfNeeded(density, w, h) {
    if (!voroData || density !== lastDensity) {
      voroData = computeVoronoi(w, h, density);
      lastDensity = density;
    }
  }

  // 各 UI コントロールの現在値を 1 つの設定オブジェクトにまとめる。
  function readSettings() {
    return {
      depthMax:   +slDepth.value(),
      spread:     +slXY.value() / 100,   // スライダー値 0〜100 を 0.0〜1.0 に変換
      refraction: +slRefract.value(),
      density:    +slStoneSize.value(),
      grout:      0.6,   // 目地線の太さ（固定値）
      scale:      1,     // 表示時は 1 倍。保存時は 2 倍に変更する。
    };
  }

  // 各スライダー横の数値ラベルを更新する。
  // 景深は 0〜1600 を 0〜200 に再マッピングして表示する。
  function updateSliderValues() {
    const depthDisplay = Math.round((+slDepth.value() / 1600) * 200);
    vDepth.html(String(depthDisplay));
    vXY.html(slXY.value());
    vRefract.html(Number(slRefract.value()).toFixed(1).replace(/\.0$/, ''));
    vStoneSize.html(slStoneSize.value());
    vStoneShape.html(slStoneShape.value());
  }

  // 左側キャンバス（元の鯉写真版）を 2 倍解像度の PNG で保存する。
  // 全パラメーターを比例拡大し、表示と保存の見た目を一致させる。
  function saveHiRes() {
    const scale = 2;
    const w = CANVAS_W * scale;
    const h = CANVAS_H * scale;
    const density = +slStoneSize.value() * scale;
    voronoiSeed = 100000 + Math.floor(+slStoneShape.value() * 1000);
    const settings = {
      depthMax:   +slDepth.value(),
      spread:     +slXY.value() / 100,
      refraction: +slRefract.value() * scale,
      density,
      grout:      0.6 * scale,  // 目地線の太さも等比拡大
      scale,
    };
    const voro = computeVoronoi(w, h, density);
    const frame = renderFrame(w, h, { ...settings, voro });
    const canvasEl = frame.output.canvas || frame.output.elt;
    p.saveCanvas(canvasEl, 'frosted_koi_590x874_hires', 'png');
    frame.output.remove();
  }

  // 右側プレビュー（4 色ポスタライズ版）を 2 倍解像度の PNG で保存する。
  function saveHiResPreview() {
    const scale = 2;
    const w = CANVAS_W * scale;
    const h = CANVAS_H * scale;
    const density = +slStoneSize.value() * scale;
    voronoiSeed = 100000 + Math.floor(+slStoneShape.value() * 1000);
    const settings = {
      depthMax:   +slDepth.value(),
      spread:     +slXY.value() / 100,
      refraction: +slRefract.value() * scale,
      density,
      grout:      0.6 * scale,
      scale,
      imgSet:     koiDotPreview,  // ポスタライズ版の鯉を使用
    };
    const voro = computeVoronoi(w, h, density);
    const frame = renderFrame(w, h, { ...settings, voro });
    const canvasEl = frame.output.canvas || frame.output.elt;
    p.saveCanvas(canvasEl, 'frosted_koi_preview_hires', 'png');
    frame.output.remove();
  }

  // Voronoi の乱数シードを振り直し、石材紋様を新たなランダム配置にする。
  function reseedVoronoi() {
    voronoiSeed = p.floor(p.random(1_000_000_000));
    lastDensity = -1;   // キャッシュを無効化して次回強制再計算
    voroData = null;
    p.redraw();
  }

  // ── p5 ライフサイクル ────────────────────────────────────────────

  // preload：setup の前に全画像リソースを読み込む。
  p.preload = function() {
    koiImg[0] = p.loadImage('KOI01.png');
    koiImg[1] = p.loadImage('KOI02.png');
    koiImg[2] = p.loadImage('KOI03.png');
  };

  // setup：キャンバス生成・右側プレビュー構築・UI イベント登録・初回描画を行う。
  p.setup = function() {
    // メインキャンバスを生成して #gs3 にマウント
    const cnv = p.createCanvas(CANVAS_W, CANVAS_H);
    cnv.parent('gs3');

    // 右側プレビュー用のネイティブ canvas を生成して #gs3b に挿入
    const previewMount = p.select('#gs3b');
    if (previewMount) {
      previewCanvas = document.createElement('canvas');
      previewCanvas.width  = PREVIEW_W;
      previewCanvas.height = PREVIEW_H;
      previewCanvas.style.display = 'block';
      previewCanvas.style.width   = PREVIEW_W + 'px';
      previewCanvas.style.height  = PREVIEW_H + 'px';
      previewMount.elt.replaceChildren(previewCanvas);
      previewCtx = previewCanvas.getContext('2d');
    }

    p.pixelDensity(1);      // Retina ディスプレイでの座標ずれを防ぐため 1 倍に固定
    p.noLoop();             // 自動再描画を止め、スライダー変更時のみ手動で redraw する
    p.imageMode(p.CORNER);
    p.textFont('sans-serif');

    // 全 UI 要素の参照を取得
    slDepth      = p.select('#slDepth');
    slXY         = p.select('#slXY');
    slRefract    = p.select('#slRefract');
    slStoneSize  = p.select('#slStoneSize');
    slStoneShape = p.select('#slStoneShape');
    btnSave        = p.select('#btnSave');
    btnSavePreview = p.select('#btnSavePreview');
    vDepth       = p.select('#vDepth');
    vXY          = p.select('#vXY');
    vRefract     = p.select('#vRefract');
    vStoneSize   = p.select('#vStoneSize');
    vStoneShape  = p.select('#vStoneShape');

    // 乱数シードを初期化（ページを開くたびに異なるシーンを生成する）
    sceneSeed   = p.floor(p.random(1_000_000_000));
    glitchSeed  = p.floor(p.random(1_000_000_000));
    voronoiSeed = 100000 + Math.floor(+slStoneShape.value() * 1000);

    // ポスタライズ版を setup で一度だけ計算し、毎フレームの再計算を避ける
    koiDotPreview = koiImg.map(img => posterizeKoiFlat(img));
    koiPosterized = koiImg.slice();

    buildSceneItems();
    voroData    = computeVoronoi(CANVAS_W, CANVAS_H, +slStoneSize.value());
    lastDensity = +slStoneSize.value();

    // スライダーイベント：値が変わったら再描画する
    slDepth.input(() => p.redraw());
    slXY.input(() => p.redraw());
    slRefract.input(() => p.redraw());
    slStoneSize.input(() => p.redraw());
    slStoneShape.input(() => {
      // 石材形状スライダーはシードも更新してキャッシュを破棄する
      voronoiSeed = 100000 + Math.floor(+slStoneShape.value() * 1000);
      lastDensity = -1;
      p.redraw();
    });

    btnSave.mousePressed(saveHiRes);
    btnSavePreview.mousePressed(saveHiResPreview);

    p.redraw();  // 初回描画を実行
  };

  // draw：redraw() が呼ばれるたびに実行され、メインキャンバスと右側プレビューを更新する。
  p.draw = function() {
    updateSliderValues();
    const settings = readSettings();
    updateVoroIfNeeded(settings.density, CANVAS_W, CANVAS_H);
    const frame = renderFrame(CANVAS_W, CANVAS_H, { ...settings, voro: voroData });
    p.background(...RGB.background);
    p.image(frame.output, 0, 0);  // オフスクリーン結果をメインキャンバスに転写
    drawPreview(settings);        // 右側プレビューを同期更新
    frame.output.remove();        // オフスクリーンバッファのメモリを解放
  };

}, document.getElementById('gs3'));

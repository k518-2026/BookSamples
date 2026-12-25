# -*- coding: utf-8 -*-
# ブラウザだけで始める教育データサイエンス【シリーズ準備編】（教育情報分析研究会）
# 本に載っている順に並べています。上から順に実行してください。
# グラフの日本語表示には japanize-matplotlib が必要です: pip install japanize-matplotlib

# ---- コード 1
1 + 1

# ---- コード 2
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt
import seaborn as sns

# ---- コード 3
# 日本語フォントのインストール（最初の1回だけ実行）
# !pip install japanize-matplotlib
import japanize_matplotlib

# ---- コード 4 （自分の CSV ファイルを用意して使うコードです）
# # CSVファイルを読み込んで「df」という表データとして記憶する
# df = pd.read_csv("test_data.csv")

# # 最初の5人分のデータを画面に表示してみる
# df.head()

# ---- コード 5
# 点数の合計を「total」という箱（変数）に入れる
total = 65 + 80 + 92
print(total) # 237 と表示される

# ---- コード 6
# 5人の小テストの点数リスト
scores = [60, 75, 82, 45, 90]

# ---- コード 7
# 生徒3人分のテスト結果を表（データフレーム）にする
df = pd.DataFrame({
    "生徒氏名": ["生徒A", "生徒B", "生徒C"],
    "数学得点": [75, 42, 88],
    "学習時間": [5.0, 1.5, 6.2]
})

print(df)

# ---- コード 8
# 数学得点の平均値を計算する
df["数学得点"].mean()

# 数学得点の中央値を計算する
df["数学得点"].median()

# 最大値を調べる
df["数学得点"].max()

# ---- コード 9
# 35人学級の数学小テスト得点ヒストグラムを描画する
import numpy as np
import matplotlib.pyplot as plt

# 日本語フォント対応
# !pip install japanize-matplotlib -q
import japanize_matplotlib

# 35人分のテスト点数サンプルを生成（平均64点前後）
np.random.seed(42)
scores = np.random.normal(loc=64, scale=12, size=35).round()
scores = np.clip(scores, 0, 100) # 0点〜100点に収める

# グラフ描画
plt.figure(figsize=(8, 4.5))
plt.hist(scores, bins=10, color='#3b82f6', edgecolor='#1e40af', alpha=0.7)
plt.axvline(np.mean(scores), color='#ef4444', linestyle='--', linewidth=2.2, label=f'クラス平均: {np.mean(scores):.1f}点')

plt.title('1年1組 数学小テストの得点分布', fontsize=13, fontweight='bold', pad=12)
plt.xlabel('テスト得点（点）', fontsize=11)
plt.ylabel('生徒数（人）', fontsize=11)
plt.xlim(30, 100)
plt.legend(frameon=True, facecolor='white', edgecolor='#cbd5e1')
plt.grid(axis='y', linestyle=':', alpha=0.6)
plt.show()

# ---- コード 10
# 必須ライブラリ
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt
import seaborn as sns

# 日本語文字化け対策
# !pip install japanize-matplotlib -q
import japanize_matplotlib

# ---- コード 11 （自分の CSV ファイルを用意して使うコードです）
# df = pd.read_csv("data.csv")     # CSV読み込み
# df.head()                         # 最初の5行を見る
# df.describe()                     # 平均・中央値・標準偏差を一括表示
# df["点数"].mean()                  # 平均値
# df["点数"].median()                # 中央値
# df["点数"].skew()                  # 歪度（歪み具合）

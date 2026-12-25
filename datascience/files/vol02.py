# -*- coding: utf-8 -*-
# ばらつきと相関の正体（教育情報分析研究会）
# 本に載っている順に並べています。上から順に実行してください。
# グラフの日本語表示には japanize-matplotlib が必要です: pip install japanize-matplotlib

# ---- コード 1
import numpy as np
import pandas as pd

# 40人のクラスのテスト得点サンプル
scores = [65, 72, 58, 80, 45, 90, 62, 77] # 抜粋

df = pd.DataFrame({"score": scores})

# Pandasのデフォルトは「N-1」で割る不偏分散
print("不偏標準偏差 (N-1):", df["score"].std())

# NumPyのデフォルトは「N」で割る標本分散 (ddof=0)
print("標本標準偏差 (N):", np.std(scores, ddof=0))

# ---- コード 2
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt
import seaborn as sns

# 日本語文字化け対策
# !pip install japanize-matplotlib -q
import japanize_matplotlib

# 120人分の5教科テスト模擬データの生成
np.random.seed(99)
n_students = 120
math = np.random.normal(65, 12, n_students)
science = math * 0.75 + np.random.normal(15, 6, n_students) # 数学と理科は強相関
japanese = np.random.normal(68, 10, n_students)
english = japanese * 0.7 + np.random.normal(18, 7, n_students) # 国語と英語は強相関
social = japanese * 0.5 + science * 0.3 + np.random.normal(12, 8, n_students)

df_exam = pd.DataFrame({
    '数学': np.clip(math, 0, 100).round(),
    '理科': np.clip(science, 0, 100).round(),
    '国語': np.clip(japanese, 0, 100).round(),
    '英語': np.clip(english, 0, 100).round(),
    '社会': np.clip(social, 0, 100).round()
})

# 相関係数の算出
corr_matrix = df_exam.corr()

# ヒートマップの描画
plt.figure(figsize=(7.5, 6))
sns.heatmap(corr_matrix, annot=True, fmt='.2f', cmap='Blues', vmin=0, vmax=1.0, square=True, linewidths=1, linecolor='white')
plt.title('1学年 5教科の学力相関行列ヒートマップ', fontsize=13, fontweight='bold', pad=12)
plt.show()

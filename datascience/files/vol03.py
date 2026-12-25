# -*- coding: utf-8 -*-
# 外れ値処理と欠損値補完の実務（教育情報分析研究会）
# 本に載っている順に並べています。上から順に実行してください。
# グラフの日本語表示には japanize-matplotlib が必要です: pip install japanize-matplotlib

# ---- コード 1
# 日本語フォントと可視化ライブラリのインストール
# !pip install japanize-matplotlib scikit-learn pandas numpy

import numpy as np
import pandas as pd
import matplotlib.pyplot as plt
import japanize_matplotlib
import seaborn as sns

print("準備完了！")

# ---- コード 2
np.random.seed(42)
n_students = 120

# 基礎データ生成
student_ids = [f"S{i:03d}" for i in range(1, n_students + 1)]
study_hours = np.random.gamma(2, 2.5, n_students) # 家庭学習時間
past_scores = 30 + 5.0 * study_hours + np.random.normal(0, 7, n_students) # 前回得点
current_scores = past_scores + np.random.normal(0, 5, n_students) # 今回得点

# スコアを0〜100に収める
past_scores = np.clip(past_scores, 15, 98)
current_scores = np.clip(current_scores, 10, 100)

df = pd.DataFrame({
    '生徒ID': student_ids,
    '学習時間_週': np.round(study_hours, 1),
    '前回得点': np.round(past_scores, 0),
    '今回得点': np.round(current_scores, 0)
})

# 意図的に「欠席・欠損（NaN）」と「外れ値」を混入させる
# 1. インフルエンザ公欠（MCAR）：完全ランダムに4名欠席
mcar_idx = [12, 45, 78, 105]
df.loc[mcar_idx, '今回得点'] = np.nan

# 2. つまずきによる白紙提出（MNAR）：前回得点が低かった生徒3名が白紙欠損
low_scorers = df[df['前回得点'] < 35].index[:3]
df.loc[low_scorers, '今回得点'] = np.nan

# 3. 外れ値の挿入（猛烈に勉強したが伸び悩んだ生徒、勉強時間ゼロの天才）
df.loc[5, ['学習時間_週', '今回得点']] = [15.0, 32.0] # SOS要支援
df.loc[88, ['学習時間_週', '今回得点']] = [0.5, 96.0]  # 先行学習型

print("データ先頭5件:")
print(df.head(10))
print("\n欠損値の個数:")
print(df.isnull().sum())

# ---- コード 3
from sklearn.experimental import enable_iterative_imputer
from sklearn.impute import IterativeImputer

# 補完用のデータフレームをコピー
df_imputed = df.copy()

# 数値列を対象にMICE補完を実行
features = ['学習時間_週', '前回得点', '今回得点']
imputer = IterativeImputer(max_iter=10, random_state=42)
df_imputed[features] = imputer.fit_transform(df[features])

# 欠損していた生徒たちの補完結果を確認
print("【欠損していた生徒の得点補完結果】")
missing_ids = df[df['今回得点'].isnull()]['生徒ID']
comparison = pd.DataFrame({
    '生徒ID': missing_ids,
    '学習時間_週': df.loc[df['今回得点'].isnull(), '学習時間_週'],
    '前回得点': df.loc[df['今回得点'].isnull(), '前回得点'],
    '補完後得点(推定値)': np.round(df_imputed.loc[df['今回得点'].isnull(), '今回得点'], 1)
})
print(comparison)

# ---- コード 4
# テューキーIQR法による外れ値検出関数
def detect_outliers_iqr(series, k=1.5):
    q25, q75 = series.quantile(0.25), series.quantile(0.75)
    iqr = q75 - q25
    lower_bound = q25 - k * iqr
    upper_bound = q75 + k * iqr
    return (series < lower_bound) | (series > upper_bound), lower_bound, upper_bound

# 学習時間と得点それぞれで判定
outlier_study, low_s, up_s = detect_outliers_iqr(df_imputed['学習時間_週'])
outlier_score, low_sc, up_sc = detect_outliers_iqr(df_imputed['今回得点'])

# 特異な組み合わせ（学習時間は非常に長いのに、得点が下位25%以下）
sos_students = df_imputed[(df_imputed['学習時間_週'] > up_s) & (df_imputed['今回得点'] < 45)]

print(f"家庭学習時間の上限フェンス: {up_s:.1f} 時間以上が統計的外れ値")
print(f"\n【至急面談推奨：SOS生徒リスト】")
for _, row in sos_students.iterrows():
    print(f"生徒ID: {row['生徒ID']} | 週学習時間: {row['学習時間_週']}時間 | 今回得点: {row['今回得点']:.0f}点 (勉強法の見直しが必要！)")

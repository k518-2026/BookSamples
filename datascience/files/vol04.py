# -*- coding: utf-8 -*-
# 直感でつかむ確率分布の世界（教育情報分析研究会）
# 本に載っている順に並べています。上から順に実行してください。
# グラフの日本語表示には japanize-matplotlib が必要です: pip install japanize-matplotlib

# ---- コード 1
# 必要なライブラリのインストール
# !pip install japanize-matplotlib scipy pandas numpy

import numpy as np
import scipy.stats as stats
import matplotlib.pyplot as plt
import japanize_matplotlib

print("環境構築完了！")

# ---- コード 2
# パラメータ設定
n_students = 10000 # 受験者数1万人
n_questions = 20   # 全20問
p_guess = 0.25     # 4択（当て推量確率25%）
pass_score = 12    # 合格ライン（12問以上＝60%）

# 二項分布に従う乱数を1万人分生成
simulated_scores = np.random.binomial(n=n_questions, p=p_guess, size=n_students)

# 合格者数の集計
pass_count = np.sum(simulated_scores >= pass_score)
pass_rate = pass_count / n_students * 100

print(f"受験生徒数: {n_students:,}名")
print(f"あてずっぽうでの平均正解数: {np.mean(simulated_scores):.2f}問 (期待値: 5.0問)")
print(f"合格者数（12問以上正解）: {pass_count}名")
print(f"勘による合格率: {pass_rate:.4f}%")

# 理論値の算出
theoretical_prob = 1.0 - stats.binom.cdf(pass_score - 1, n_questions, p_guess)
print(f"数学的理論確率: {theoretical_prob * 100:.4f}%")

# ---- コード 3
# 1日あたりの平均来室者数
lambda_val = 3.5

print(f"【保健室来室生徒数のリスク判定マトリクス（平均: {lambda_val}人/日）】\n")
cumulative = 0
for k in range(0, 12):
    prob = stats.poisson.pmf(k, lambda_val)
    # その人数以上発生する確率
    prob_exceed = 1.0 - stats.poisson.cdf(k - 1, lambda_val)
    status = "正常範囲"
    if prob_exceed < 0.05:
        status = "要注意（約20日に1回）"
    if prob_exceed < 0.01:
        status = "緊急アラート（管理職即時報告）"
    
    print(f"来室 {k:2d}人: 単独確率 {prob*100:5.2f}% | 累積確率 {prob_exceed*100:5.2f}% -> {status}")

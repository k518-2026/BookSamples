# -*- coding: utf-8 -*-
# 平均点の罠と教育データの見取り図（教育情報分析研究会）
# 本に載っている順に並べています。上から順に実行してください。
# グラフの日本語表示には japanize-matplotlib が必要です: pip install japanize-matplotlib

# ---- コード 1
# 歪んだ分布のPython診断コード（40人学級のテスト得点シミュレーション）
import numpy as np
import pandas as pd
from scipy import stats

np.random.seed(10)
# 難易度が高く、多くの生徒が低い点数に固まり一部が得点した状況（ガンマ分布）
scores = np.random.gamma(shape=3.0, scale=12.0, size=40)
scores = np.clip(scores, 0, 100).round()

df_scores = pd.DataFrame({"score": scores})

print(f"平均点: {df_scores['score'].mean():.1f} 点")
print(f"中央値: {df_scores['score'].median():.1f} 点")
print(f"歪度 (Skewness): {stats.skew(df_scores['score']):.2f}")

# ---- コード 2
import pandas as pd
import numpy as np
from scipy import stats

def analyze_classroom_exam(csv_path: str):
    """
    学級のテスト結果を多角的に分析し、学力二極化や要支援生徒を診断する関数
    """
    df = pd.read_csv(csv_path)
    
    print("=" * 60)
    print("【学校教育用・探索的テストデータ分析 (EDA) レポート】")
    print("=" * 60)
    
    for class_name, group in df.groupby("class"):
        scores = group["math_score"].dropna()
        hours = group["study_hours"].dropna()
        
        # 基本統計量
        mean_score = scores.mean()
        median_score = scores.median()
        q25 = scores.quantile(0.25)
        q75 = scores.quantile(0.75)
        iqr = q75 - q25
        skew_score = stats.skew(scores)
        
        # 外れ値（要支援ライン）
        lower_bound = q25 - 1.5 * iqr
        support_students = group[group["math_score"] < lower_bound]
        
        print(f"\n■ 学級: {class_name} (生徒数: {len(group)} 名)")
        print(f"  ・平均点: {mean_score:.1f} 点 / 中央値: {median_score:.1f} 点")
        print(f"  ・四分位範囲 (IQR): {iqr:.1f} 点 (第1四分位: {q25:.1f}点 〜 第3四分位: {q75:.1f}点)")
        print(f"  ・歪度 (Skewness): {skew_score:+.2f}")
        
        # 相関係数
        if len(hours) > 0:
            r_val, _ = stats.pearsonr(hours, scores)
            print(f"  ・学習時間と得点の相関 (r): {r_val:.2f}")
            
        # 診断コメント
        if abs(mean_score - median_score) >= 5.0 or abs(skew_score) >= 0.8:
            print("  ⚠️ 【注意】点数の分布が大きく偏っています。平均点での評価は避けてください。")
            
        if len(support_students) > 0:
            print(f"  🚨 【要支援生徒の検知】下限基準({lower_bound:.1f}点)未満の生徒が {len(support_students)} 名います。")
            for _, st in support_students.iterrows():
                print(f"      - 生徒ID: {st['student_id']} (得点: {st['math_score']}点, 勉強時間: {st['study_hours']}h)")
        else:
            print("  ✅ 統計的下限から孤立した極端な要支援生徒はいません。")

# 実行シミュレーション用コード（Google Colabですぐに動作確認できます）
if __name__ == "__main__":
    np.random.seed(42)
    # 2クラス分の模擬データ生成
    c1_scores = np.random.normal(68, 10, 35) # 1年1組：標準クラス
    c2_scores = np.concatenate([np.random.normal(35, 6, 18), np.random.normal(85, 5, 17)]) # 1年2組：二極化クラス
    c2_scores = np.append(c2_scores, [5]) # 外れ値1名追加
    
    mock_df = pd.DataFrame({
        "student_id": [f"S{i:03d}" for i in range(1, len(c1_scores) + len(c2_scores) + 1)],
        "class": ["1年1組"] * len(c1_scores) + ["1年2組"] * len(c2_scores),
        "math_score": np.concatenate([c1_scores, c2_scores]).round(),
        "study_hours": np.random.uniform(2, 15, len(c1_scores) + len(c2_scores)).round(1)
    })
    mock_df.to_csv("exam_scores_sample.csv", index=False)
    analyze_classroom_exam("exam_scores_sample.csv")

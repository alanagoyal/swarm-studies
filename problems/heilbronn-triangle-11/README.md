# heilbronn problem in a triangle, n = 11

**goal:** maximize the score.

## the problem in plain english

place 11 dots inside a triangle of area 1. any three dots form a little triangle, and some of these will be skinny or tiny. arrange the dots so that even the smallest of all 165 little triangles is as big as possible. score = the area of that smallest triangle.

## why it's interesting

heilbronn's problem (around 1950) is a classic of discrete geometry: how evenly can points be spread so that no three are nearly in a line? the asymptotic question is still open after decades of work by komlós, pintz, szemerédi, roth and others, and exact optima are known only for small n (n ≤ 10 in a triangle, the last three proved with computer help in nov 2026). for n = 11, google deepmind's alphaevolve (may 2025) beat the previous best (about 0.036) with 0.03653. that record has stood for 18 months, even though it is now a standard benchmark for ai search systems and the record tables are being actively improved for other n.

## exact definition and score

the problem is affine-invariant (an affine map scales all areas by the same factor), so the triangle's shape does not matter. we use the right triangle T with vertices (0,0), (1,0), (0,1), which has area 1/2, as does tej stead's record site. a candidate is 11 points with, exactly, x ≥ 0, y ≥ 0, x + y ≤ 1 (the boundary is allowed). the score is normalized by the area of T:

  **score = min over all triples {i,j,k} of area(p_i,p_j,p_k) / area(T) = min |(x_j−x_i)(y_k−y_i) − (x_k−x_i)(y_j−y_i)|**

computed exactly with rationals. this equals the "unit-area triangle" value used by alphaevolve (equilateral triangle, area-normalized) and by the record site. note: some papers use the right triangle without normalizing, which reports half of this number.

## record

- **0.0365298898800302…**, the smallest positive root of a degree-16 integer polynomial, found by **alphaevolve (google deepmind), 2025**.
- source: tej stead's heilbronn record site, https://math.tejstead.com/heilbronn/triangle/11/ (checked 2026-12-02; the site lists new records for other n as recently as 2026-11-30). quote: "Triangle, n = 11 record A = the smallest positive root of 386726293821797392786129 x^16 + … = 0.0365298898800302164248471279615801122384728660 … Found by AlphaEvolve, June 2025." the original announcement is in alphaevolve's results notebook (B.9): "For n=11, the SOTA was 0.036, and AlphaEvolve found a construction with minimum area larger than 0.0365."
- `record/candidate.json` holds the site's `points.json` coordinates: the exact optimum of the 17-way tie system, rounded to 30 decimals. our checker gives exactly the fraction the site publishes for those rounded points: 1141559058750944263276472748774451946939013445321701734187/3.125e58 = 0.0365298898800302164248471279607824…, which is 7e-31 below the algebraic value. that fraction is our record number.
- alphaevolve's own float coordinates (equilateral frame) are not exactly valid after conversion to this frame: one point lands 1.4e-17 outside the triangle. so we use the site's exact-rounded coordinates.
- why n = 11 in a triangle: it is the case ai improved, the optimum is unknown, the record table is authoritative (stead's site keeps exact coordinates, provenance and an in-browser rational verifier; friedman's old heilbronn pages, which alphaevolve cited, no longer load), and 165 triples make checking instant. (in the unit square, alphaevolve beat no records. square n = 13, karpov 2011, would be the "AI has not improved it" alternative.)

## candidate format

```json
{"points": [["0.144030940893", "0.855969059106"], [x, y], ...]}
```

exactly 11 pairs `[x, y]`, each an integer or a decimal string (at most 120 digits; bare json decimals are read as their exact decimal text), in the right-triangle frame above. duplicate or collinear points are allowed but score 0. runs in milliseconds.

## baseline

`baseline/baseline.py` runs about 40 s of random restarts plus hill climbing (move one point, keep the move if the smallest triangle doesn't shrink) on a 1e-9 grid. score **0.027942541847791782** (`baseline/candidate.json`, `baseline/score.json`), about 76% of the record.

## difficulty judgment

- **reaching 0.036 (the pre-alphaevolve level):** moderate. it needs a proper max-min optimizer (for example, linear programming on the near-tight triangles or a smoothed minimum) plus many restarts.
- **matching 0.03653:** hard. the record has 17 triangles tied at the minimum, which is a rigid, highly balanced structure.
- **beating it:** very hard and possibly impossible (it may be optimal). many ai systems use this exact instance as a benchmark target, and none has reported a better value in 18 months. the score is continuous, so "fraction of record reached" is still informative.
- caution: the record coordinates are public. block or log web access during experiments.

import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row954 : Erdos1011Row := ⟨[(67, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row955 : Erdos1011Row := ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row958 : Erdos1011Row := ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row960 : Erdos1011Row := ⟨[(7, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row961 : Erdos1011Row := ⟨[(8, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row962 : Erdos1011Row := ⟨[(36, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row965 : Erdos1011Row := ⟨[(67, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row966 : Erdos1011Row := ⟨[(68, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row970 : Erdos1011Row := ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row973 : Erdos1011Row := ⟨[(36, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row976 : Erdos1011Row := ⟨[(67, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row977 : Erdos1011Row := ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk39 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row954,n41SharedS10A5L5R127J101T3Kind0Row955,n41SharedS10A5L5R127J101T3Kind0Row958,n41SharedS10A5L5R127J101T3Kind0Row960,n41SharedS10A5L5R127J101T3Kind0Row961,n41SharedS10A5L5R127J101T3Kind0Row962,n41SharedS10A5L5R127J101T3Kind0Row965,n41SharedS10A5L5R127J101T3Kind0Row966,n41SharedS10A5L5R127J101T3Kind0Row970,n41SharedS10A5L5R127J101T3Kind0Row973,n41SharedS10A5L5R127J101T3Kind0Row976,n41SharedS10A5L5R127J101T3Kind0Row977]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk39_eq : n41SharedS10A5L5R127J101T3Kind0Chunk39 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [954, 955, 958, 960, 961, 962, 965, 966, 970, 973, 976, 977] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk39_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk39, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk39_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row954_sub : n41SharedS10A5L5R127J101T3Kind0Row954 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row954_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row955_sub : n41SharedS10A5L5R127J101T3Kind0Row955 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row955_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row958_sub : n41SharedS10A5L5R127J101T3Kind0Row958 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row958_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row960_sub : n41SharedS10A5L5R127J101T3Kind0Row960 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row960_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row961_sub : n41SharedS10A5L5R127J101T3Kind0Row961 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row961_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row962_sub : n41SharedS10A5L5R127J101T3Kind0Row962 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row962_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row965_sub : n41SharedS10A5L5R127J101T3Kind0Row965 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row965_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row966_sub : n41SharedS10A5L5R127J101T3Kind0Row966 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row966_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row970_sub : n41SharedS10A5L5R127J101T3Kind0Row970 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row970_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row973_sub : n41SharedS10A5L5R127J101T3Kind0Row973 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row973_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row976_sub : n41SharedS10A5L5R127J101T3Kind0Row976 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row976_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row977_sub : n41SharedS10A5L5R127J101T3Kind0Row977 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row977_sub
end ProofLab.Erdos1011N41

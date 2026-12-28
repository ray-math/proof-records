import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row973 : Erdos1011Row := ⟨[(36, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row974 : Erdos1011Row := ⟨[(37, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row976 : Erdos1011Row := ⟨[(67, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row977 : Erdos1011Row := ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row978 : Erdos1011Row := ⟨[(78, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row980 : Erdos1011Row := ⟨[(46, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row981 : Erdos1011Row := ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row982 : Erdos1011Row := ⟨[(48, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row983 : Erdos1011Row := ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row984 : Erdos1011Row := ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row987 : Erdos1011Row := ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row988 : Erdos1011Row := ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk40 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row973,n41SharedS10A5L5R127J101T4Kind0Row974,n41SharedS10A5L5R127J101T4Kind0Row976,n41SharedS10A5L5R127J101T4Kind0Row977,n41SharedS10A5L5R127J101T4Kind0Row978,n41SharedS10A5L5R127J101T4Kind0Row980,n41SharedS10A5L5R127J101T4Kind0Row981,n41SharedS10A5L5R127J101T4Kind0Row982,n41SharedS10A5L5R127J101T4Kind0Row983,n41SharedS10A5L5R127J101T4Kind0Row984,n41SharedS10A5L5R127J101T4Kind0Row987,n41SharedS10A5L5R127J101T4Kind0Row988]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk40_eq : n41SharedS10A5L5R127J101T4Kind0Chunk40 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [973, 974, 976, 977, 978, 980, 981, 982, 983, 984, 987, 988] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk40_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk40, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk40_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row973_sub : n41SharedS10A5L5R127J101T4Kind0Row973 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row973_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row974_sub : n41SharedS10A5L5R127J101T4Kind0Row974 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row974_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row976_sub : n41SharedS10A5L5R127J101T4Kind0Row976 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row976_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row977_sub : n41SharedS10A5L5R127J101T4Kind0Row977 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row977_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row978_sub : n41SharedS10A5L5R127J101T4Kind0Row978 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row978_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row980_sub : n41SharedS10A5L5R127J101T4Kind0Row980 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row980_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row981_sub : n41SharedS10A5L5R127J101T4Kind0Row981 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row981_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row982_sub : n41SharedS10A5L5R127J101T4Kind0Row982 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row982_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row983_sub : n41SharedS10A5L5R127J101T4Kind0Row983 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row983_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row984_sub : n41SharedS10A5L5R127J101T4Kind0Row984 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row984_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row987_sub : n41SharedS10A5L5R127J101T4Kind0Row987 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row987_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row988_sub : n41SharedS10A5L5R127J101T4Kind0Row988 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row988_sub
end ProofLab.Erdos1011N41

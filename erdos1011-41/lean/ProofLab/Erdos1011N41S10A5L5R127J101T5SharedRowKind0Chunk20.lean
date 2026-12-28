import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row948 : Erdos1011Row := ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row951 : Erdos1011Row := ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row958 : Erdos1011Row := ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row960 : Erdos1011Row := ⟨[(7, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row961 : Erdos1011Row := ⟨[(8, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row962 : Erdos1011Row := ⟨[(36, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row970 : Erdos1011Row := ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row981 : Erdos1011Row := ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row982 : Erdos1011Row := ⟨[(48, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row987 : Erdos1011Row := ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row988 : Erdos1011Row := ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1003 : Erdos1011Row := ⟨[(47, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk20 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row948,n41SharedS10A5L5R127J101T5Kind0Row951,n41SharedS10A5L5R127J101T5Kind0Row958,n41SharedS10A5L5R127J101T5Kind0Row960,n41SharedS10A5L5R127J101T5Kind0Row961,n41SharedS10A5L5R127J101T5Kind0Row962,n41SharedS10A5L5R127J101T5Kind0Row970,n41SharedS10A5L5R127J101T5Kind0Row981,n41SharedS10A5L5R127J101T5Kind0Row982,n41SharedS10A5L5R127J101T5Kind0Row987,n41SharedS10A5L5R127J101T5Kind0Row988,n41SharedS10A5L5R127J101T5Kind0Row1003]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk20_eq : n41SharedS10A5L5R127J101T5Kind0Chunk20 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [948, 951, 958, 960, 961, 962, 970, 981, 982, 987, 988, 1003] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk20_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk20, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk20_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row948_sub : n41SharedS10A5L5R127J101T5Kind0Row948 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row948_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row951_sub : n41SharedS10A5L5R127J101T5Kind0Row951 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row951_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row958_sub : n41SharedS10A5L5R127J101T5Kind0Row958 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row958_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row960_sub : n41SharedS10A5L5R127J101T5Kind0Row960 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row960_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row961_sub : n41SharedS10A5L5R127J101T5Kind0Row961 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row961_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row962_sub : n41SharedS10A5L5R127J101T5Kind0Row962 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row962_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row970_sub : n41SharedS10A5L5R127J101T5Kind0Row970 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row970_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row981_sub : n41SharedS10A5L5R127J101T5Kind0Row981 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row981_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row982_sub : n41SharedS10A5L5R127J101T5Kind0Row982 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row982_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row987_sub : n41SharedS10A5L5R127J101T5Kind0Row987 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row987_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row988_sub : n41SharedS10A5L5R127J101T5Kind0Row988 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row988_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1003_sub : n41SharedS10A5L5R127J101T5Kind0Row1003 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1003_sub
end ProofLab.Erdos1011N41

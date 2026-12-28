import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row965 : Erdos1011Row := ⟨[(67, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row966 : Erdos1011Row := ⟨[(68, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row970 : Erdos1011Row := ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row974 : Erdos1011Row := ⟨[(37, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row976 : Erdos1011Row := ⟨[(67, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row977 : Erdos1011Row := ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row981 : Erdos1011Row := ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row983 : Erdos1011Row := ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row984 : Erdos1011Row := ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row987 : Erdos1011Row := ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row988 : Erdos1011Row := ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row992 : Erdos1011Row := ⟨[(47, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk31 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row965,n41SharedS10A5L5R253J101T3Kind0Row966,n41SharedS10A5L5R253J101T3Kind0Row970,n41SharedS10A5L5R253J101T3Kind0Row974,n41SharedS10A5L5R253J101T3Kind0Row976,n41SharedS10A5L5R253J101T3Kind0Row977,n41SharedS10A5L5R253J101T3Kind0Row981,n41SharedS10A5L5R253J101T3Kind0Row983,n41SharedS10A5L5R253J101T3Kind0Row984,n41SharedS10A5L5R253J101T3Kind0Row987,n41SharedS10A5L5R253J101T3Kind0Row988,n41SharedS10A5L5R253J101T3Kind0Row992]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk31_eq : n41SharedS10A5L5R253J101T3Kind0Chunk31 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [965, 966, 970, 974, 976, 977, 981, 983, 984, 987, 988, 992] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk31_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk31, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk31_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row965_sub : n41SharedS10A5L5R253J101T3Kind0Row965 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row965_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row966_sub : n41SharedS10A5L5R253J101T3Kind0Row966 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row966_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row970_sub : n41SharedS10A5L5R253J101T3Kind0Row970 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row970_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row974_sub : n41SharedS10A5L5R253J101T3Kind0Row974 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row974_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row976_sub : n41SharedS10A5L5R253J101T3Kind0Row976 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row976_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row977_sub : n41SharedS10A5L5R253J101T3Kind0Row977 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row977_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row981_sub : n41SharedS10A5L5R253J101T3Kind0Row981 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row981_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row983_sub : n41SharedS10A5L5R253J101T3Kind0Row983 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row983_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row984_sub : n41SharedS10A5L5R253J101T3Kind0Row984 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row984_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row987_sub : n41SharedS10A5L5R253J101T3Kind0Row987 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row987_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row988_sub : n41SharedS10A5L5R253J101T3Kind0Row988 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row988_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row992_sub : n41SharedS10A5L5R253J101T3Kind0Row992 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row992_sub
end ProofLab.Erdos1011N41

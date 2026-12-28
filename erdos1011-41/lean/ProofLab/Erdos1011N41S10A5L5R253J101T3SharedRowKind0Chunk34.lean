import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1032 : Erdos1011Row := ⟨[(57, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1033 : Erdos1011Row := ⟨[(58, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1034 : Erdos1011Row := ⟨[(67, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1035 : Erdos1011Row := ⟨[(68, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1036 : Erdos1011Row := ⟨[(78, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1040 : Erdos1011Row := ⟨[(27, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1041 : Erdos1011Row := ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1043 : Erdos1011Row := ⟨[(57, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1044 : Erdos1011Row := ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1045 : Erdos1011Row := ⟨[(67, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1046 : Erdos1011Row := ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1047 : Erdos1011Row := ⟨[(78, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk34 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1032,n41SharedS10A5L5R253J101T3Kind0Row1033,n41SharedS10A5L5R253J101T3Kind0Row1034,n41SharedS10A5L5R253J101T3Kind0Row1035,n41SharedS10A5L5R253J101T3Kind0Row1036,n41SharedS10A5L5R253J101T3Kind0Row1040,n41SharedS10A5L5R253J101T3Kind0Row1041,n41SharedS10A5L5R253J101T3Kind0Row1043,n41SharedS10A5L5R253J101T3Kind0Row1044,n41SharedS10A5L5R253J101T3Kind0Row1045,n41SharedS10A5L5R253J101T3Kind0Row1046,n41SharedS10A5L5R253J101T3Kind0Row1047]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk34_eq : n41SharedS10A5L5R253J101T3Kind0Chunk34 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1032, 1033, 1034, 1035, 1036, 1040, 1041, 1043, 1044, 1045, 1046, 1047] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk34_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk34, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk34_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1032_sub : n41SharedS10A5L5R253J101T3Kind0Row1032 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1032_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1033_sub : n41SharedS10A5L5R253J101T3Kind0Row1033 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1033_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1034_sub : n41SharedS10A5L5R253J101T3Kind0Row1034 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1034_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1035_sub : n41SharedS10A5L5R253J101T3Kind0Row1035 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1035_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1036_sub : n41SharedS10A5L5R253J101T3Kind0Row1036 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1036_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1040_sub : n41SharedS10A5L5R253J101T3Kind0Row1040 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1040_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1041_sub : n41SharedS10A5L5R253J101T3Kind0Row1041 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1041_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1043_sub : n41SharedS10A5L5R253J101T3Kind0Row1043 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1043_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1044_sub : n41SharedS10A5L5R253J101T3Kind0Row1044 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1044_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1045_sub : n41SharedS10A5L5R253J101T3Kind0Row1045 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1045_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1046_sub : n41SharedS10A5L5R253J101T3Kind0Row1046 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1046_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1047_sub : n41SharedS10A5L5R253J101T3Kind0Row1047 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1047_sub
end ProofLab.Erdos1011N41

import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row777 : Erdos1011Row := ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row779 : Erdos1011Row := ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row781 : Erdos1011Row := ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row782 : Erdos1011Row := ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row784 : Erdos1011Row := ⟨[(78, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row787 : Erdos1011Row := ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row789 : Erdos1011Row := ⟨[(37, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row791 : Erdos1011Row := ⟨[(78, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row793 : Erdos1011Row := ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row795 : Erdos1011Row := ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row798 : Erdos1011Row := ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row800 : Erdos1011Row := ⟨[(47, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk21 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row777,n41SharedS10A6L5StarR509J229T3Kind0Row779,n41SharedS10A6L5StarR509J229T3Kind0Row781,n41SharedS10A6L5StarR509J229T3Kind0Row782,n41SharedS10A6L5StarR509J229T3Kind0Row784,n41SharedS10A6L5StarR509J229T3Kind0Row787,n41SharedS10A6L5StarR509J229T3Kind0Row789,n41SharedS10A6L5StarR509J229T3Kind0Row791,n41SharedS10A6L5StarR509J229T3Kind0Row793,n41SharedS10A6L5StarR509J229T3Kind0Row795,n41SharedS10A6L5StarR509J229T3Kind0Row798,n41SharedS10A6L5StarR509J229T3Kind0Row800]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk21_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [777, 779, 781, 782, 784, 787, 789, 791, 793, 795, 798, 800] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk21, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk21_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row777_sub : n41SharedS10A6L5StarR509J229T3Kind0Row777 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row777_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row779_sub : n41SharedS10A6L5StarR509J229T3Kind0Row779 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row779_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row781_sub : n41SharedS10A6L5StarR509J229T3Kind0Row781 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row781_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row782_sub : n41SharedS10A6L5StarR509J229T3Kind0Row782 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row782_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row784_sub : n41SharedS10A6L5StarR509J229T3Kind0Row784 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row784_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row787_sub : n41SharedS10A6L5StarR509J229T3Kind0Row787 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row787_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row789_sub : n41SharedS10A6L5StarR509J229T3Kind0Row789 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row789_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row791_sub : n41SharedS10A6L5StarR509J229T3Kind0Row791 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row791_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row793_sub : n41SharedS10A6L5StarR509J229T3Kind0Row793 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row793_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row795_sub : n41SharedS10A6L5StarR509J229T3Kind0Row795 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row795_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row798_sub : n41SharedS10A6L5StarR509J229T3Kind0Row798 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row798_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row800_sub : n41SharedS10A6L5StarR509J229T3Kind0Row800 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row800_sub
end ProofLab.Erdos1011N41

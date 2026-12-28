import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row793 : Erdos1011Row := ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row795 : Erdos1011Row := ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row798 : Erdos1011Row := ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row800 : Erdos1011Row := ⟨[(47, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row802 : Erdos1011Row := ⟨[(78, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row806 : Erdos1011Row := ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row807 : Erdos1011Row := ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row809 : Erdos1011Row := ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row812 : Erdos1011Row := ⟨[(58, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row817 : Erdos1011Row := ⟨[(8, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row819 : Erdos1011Row := ⟨[(58, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row822 : Erdos1011Row := ⟨[(15, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk20 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row793,n41SharedS10A6L5StarR511J229T2Kind0Row795,n41SharedS10A6L5StarR511J229T2Kind0Row798,n41SharedS10A6L5StarR511J229T2Kind0Row800,n41SharedS10A6L5StarR511J229T2Kind0Row802,n41SharedS10A6L5StarR511J229T2Kind0Row806,n41SharedS10A6L5StarR511J229T2Kind0Row807,n41SharedS10A6L5StarR511J229T2Kind0Row809,n41SharedS10A6L5StarR511J229T2Kind0Row812,n41SharedS10A6L5StarR511J229T2Kind0Row817,n41SharedS10A6L5StarR511J229T2Kind0Row819,n41SharedS10A6L5StarR511J229T2Kind0Row822]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk20_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk20 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [793, 795, 798, 800, 802, 806, 807, 809, 812, 817, 819, 822] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk20, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk20_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row793_sub : n41SharedS10A6L5StarR511J229T2Kind0Row793 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row793_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row795_sub : n41SharedS10A6L5StarR511J229T2Kind0Row795 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row795_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row798_sub : n41SharedS10A6L5StarR511J229T2Kind0Row798 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row798_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row800_sub : n41SharedS10A6L5StarR511J229T2Kind0Row800 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row800_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row802_sub : n41SharedS10A6L5StarR511J229T2Kind0Row802 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row802_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row806_sub : n41SharedS10A6L5StarR511J229T2Kind0Row806 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row806_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row807_sub : n41SharedS10A6L5StarR511J229T2Kind0Row807 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row807_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row809_sub : n41SharedS10A6L5StarR511J229T2Kind0Row809 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row809_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row812_sub : n41SharedS10A6L5StarR511J229T2Kind0Row812 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row812_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row817_sub : n41SharedS10A6L5StarR511J229T2Kind0Row817 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row817_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row819_sub : n41SharedS10A6L5StarR511J229T2Kind0Row819 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row819_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row822_sub : n41SharedS10A6L5StarR511J229T2Kind0Row822 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row822_sub
end ProofLab.Erdos1011N41

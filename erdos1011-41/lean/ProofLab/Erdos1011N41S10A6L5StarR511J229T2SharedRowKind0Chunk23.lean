import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row880 : Erdos1011Row := ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row881 : Erdos1011Row := ⟨[(78, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row884 : Erdos1011Row := ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row885 : Erdos1011Row := ⟨[(17, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row887 : Erdos1011Row := ⟨[(45, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row888 : Erdos1011Row := ⟨[(47, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row891 : Erdos1011Row := ⟨[(58, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row897 : Erdos1011Row := ⟨[(28, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row902 : Erdos1011Row := ⟨[(58, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row906 : Erdos1011Row := ⟨[(68, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row907 : Erdos1011Row := ⟨[(78, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row911 : Erdos1011Row := ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk23 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row880,n41SharedS10A6L5StarR511J229T2Kind0Row881,n41SharedS10A6L5StarR511J229T2Kind0Row884,n41SharedS10A6L5StarR511J229T2Kind0Row885,n41SharedS10A6L5StarR511J229T2Kind0Row887,n41SharedS10A6L5StarR511J229T2Kind0Row888,n41SharedS10A6L5StarR511J229T2Kind0Row891,n41SharedS10A6L5StarR511J229T2Kind0Row897,n41SharedS10A6L5StarR511J229T2Kind0Row902,n41SharedS10A6L5StarR511J229T2Kind0Row906,n41SharedS10A6L5StarR511J229T2Kind0Row907,n41SharedS10A6L5StarR511J229T2Kind0Row911]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk23_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk23 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [880, 881, 884, 885, 887, 888, 891, 897, 902, 906, 907, 911] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk23, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk23_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row880_sub : n41SharedS10A6L5StarR511J229T2Kind0Row880 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row880_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row881_sub : n41SharedS10A6L5StarR511J229T2Kind0Row881 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row881_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row884_sub : n41SharedS10A6L5StarR511J229T2Kind0Row884 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row884_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row885_sub : n41SharedS10A6L5StarR511J229T2Kind0Row885 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row885_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row887_sub : n41SharedS10A6L5StarR511J229T2Kind0Row887 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row887_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row888_sub : n41SharedS10A6L5StarR511J229T2Kind0Row888 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row888_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row891_sub : n41SharedS10A6L5StarR511J229T2Kind0Row891 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row891_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row897_sub : n41SharedS10A6L5StarR511J229T2Kind0Row897 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row897_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row902_sub : n41SharedS10A6L5StarR511J229T2Kind0Row902 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row902_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row906_sub : n41SharedS10A6L5StarR511J229T2Kind0Row906 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row906_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row907_sub : n41SharedS10A6L5StarR511J229T2Kind0Row907 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row907_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row911_sub : n41SharedS10A6L5StarR511J229T2Kind0Row911 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row911_sub
end ProofLab.Erdos1011N41

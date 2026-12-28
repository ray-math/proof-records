import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row765 : Erdos1011Row := ⟨[(28, (1 : Int)), (488, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row766 : Erdos1011Row := ⟨[(78, (1 : Int)), (488, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row770 : Erdos1011Row := ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row772 : Erdos1011Row := ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row773 : Erdos1011Row := ⟨[(78, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row775 : Erdos1011Row := ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row777 : Erdos1011Row := ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row779 : Erdos1011Row := ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row781 : Erdos1011Row := ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row787 : Erdos1011Row := ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row789 : Erdos1011Row := ⟨[(37, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row791 : Erdos1011Row := ⟨[(78, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk19 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row765,n41SharedS10A6L5StarR511J229T2Kind0Row766,n41SharedS10A6L5StarR511J229T2Kind0Row770,n41SharedS10A6L5StarR511J229T2Kind0Row772,n41SharedS10A6L5StarR511J229T2Kind0Row773,n41SharedS10A6L5StarR511J229T2Kind0Row775,n41SharedS10A6L5StarR511J229T2Kind0Row777,n41SharedS10A6L5StarR511J229T2Kind0Row779,n41SharedS10A6L5StarR511J229T2Kind0Row781,n41SharedS10A6L5StarR511J229T2Kind0Row787,n41SharedS10A6L5StarR511J229T2Kind0Row789,n41SharedS10A6L5StarR511J229T2Kind0Row791]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk19_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk19 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [765, 766, 770, 772, 773, 775, 777, 779, 781, 787, 789, 791] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk19, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk19_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row765_sub : n41SharedS10A6L5StarR511J229T2Kind0Row765 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row765_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row766_sub : n41SharedS10A6L5StarR511J229T2Kind0Row766 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row766_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row770_sub : n41SharedS10A6L5StarR511J229T2Kind0Row770 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row770_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row772_sub : n41SharedS10A6L5StarR511J229T2Kind0Row772 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row772_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row773_sub : n41SharedS10A6L5StarR511J229T2Kind0Row773 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row773_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row775_sub : n41SharedS10A6L5StarR511J229T2Kind0Row775 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row775_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row777_sub : n41SharedS10A6L5StarR511J229T2Kind0Row777 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row777_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row779_sub : n41SharedS10A6L5StarR511J229T2Kind0Row779 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row779_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row781_sub : n41SharedS10A6L5StarR511J229T2Kind0Row781 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row781_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row787_sub : n41SharedS10A6L5StarR511J229T2Kind0Row787 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row787_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row789_sub : n41SharedS10A6L5StarR511J229T2Kind0Row789 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row789_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row791_sub : n41SharedS10A6L5StarR511J229T2Kind0Row791 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row791_sub
end ProofLab.Erdos1011N41

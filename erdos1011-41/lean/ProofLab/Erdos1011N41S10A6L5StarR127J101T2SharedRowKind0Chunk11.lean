import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row328 : Erdos1011Row := ⟨[(35, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row329 : Erdos1011Row := ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row330 : Erdos1011Row := ⟨[(57, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row332 : Erdos1011Row := ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row334 : Erdos1011Row := ⟨[(7, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row335 : Erdos1011Row := ⟨[(35, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row336 : Erdos1011Row := ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row337 : Erdos1011Row := ⟨[(57, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row340 : Erdos1011Row := ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row342 : Erdos1011Row := ⟨[(35, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row343 : Erdos1011Row := ⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row344 : Erdos1011Row := ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk11 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row328,n41SharedS10A6L5StarR127J101T2Kind0Row329,n41SharedS10A6L5StarR127J101T2Kind0Row330,n41SharedS10A6L5StarR127J101T2Kind0Row332,n41SharedS10A6L5StarR127J101T2Kind0Row334,n41SharedS10A6L5StarR127J101T2Kind0Row335,n41SharedS10A6L5StarR127J101T2Kind0Row336,n41SharedS10A6L5StarR127J101T2Kind0Row337,n41SharedS10A6L5StarR127J101T2Kind0Row340,n41SharedS10A6L5StarR127J101T2Kind0Row342,n41SharedS10A6L5StarR127J101T2Kind0Row343,n41SharedS10A6L5StarR127J101T2Kind0Row344]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk11_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [328, 329, 330, 332, 334, 335, 336, 337, 340, 342, 343, 344] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk11, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row328_sub : n41SharedS10A6L5StarR127J101T2Kind0Row328 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row328_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row329_sub : n41SharedS10A6L5StarR127J101T2Kind0Row329 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row329_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row330_sub : n41SharedS10A6L5StarR127J101T2Kind0Row330 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row330_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row332_sub : n41SharedS10A6L5StarR127J101T2Kind0Row332 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row332_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row334_sub : n41SharedS10A6L5StarR127J101T2Kind0Row334 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row334_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row335_sub : n41SharedS10A6L5StarR127J101T2Kind0Row335 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row335_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row336_sub : n41SharedS10A6L5StarR127J101T2Kind0Row336 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row336_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row337_sub : n41SharedS10A6L5StarR127J101T2Kind0Row337 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row337_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row340_sub : n41SharedS10A6L5StarR127J101T2Kind0Row340 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row340_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row342_sub : n41SharedS10A6L5StarR127J101T2Kind0Row342 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row342_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row343_sub : n41SharedS10A6L5StarR127J101T2Kind0Row343 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row343_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row344_sub : n41SharedS10A6L5StarR127J101T2Kind0Row344 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row344_sub
end ProofLab.Erdos1011N41

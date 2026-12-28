import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row2549 : Erdos1011Row := ⟨[(57, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2550 : Erdos1011Row := ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2551 : Erdos1011Row := ⟨[(59, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2556 : Erdos1011Row := ⟨[(79, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2576 : Erdos1011Row := ⟨[(26, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2577 : Erdos1011Row := ⟨[(27, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2578 : Erdos1011Row := ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2579 : Erdos1011Row := ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2580 : Erdos1011Row := ⟨[(56, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2581 : Erdos1011Row := ⟨[(57, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2582 : Erdos1011Row := ⟨[(58, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2583 : Erdos1011Row := ⟨[(59, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk24 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row2549,n41SharedS10A6L5StarR63J37T2Kind0Row2550,n41SharedS10A6L5StarR63J37T2Kind0Row2551,n41SharedS10A6L5StarR63J37T2Kind0Row2556,n41SharedS10A6L5StarR63J37T2Kind0Row2576,n41SharedS10A6L5StarR63J37T2Kind0Row2577,n41SharedS10A6L5StarR63J37T2Kind0Row2578,n41SharedS10A6L5StarR63J37T2Kind0Row2579,n41SharedS10A6L5StarR63J37T2Kind0Row2580,n41SharedS10A6L5StarR63J37T2Kind0Row2581,n41SharedS10A6L5StarR63J37T2Kind0Row2582,n41SharedS10A6L5StarR63J37T2Kind0Row2583]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk24_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk24 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [2549, 2550, 2551, 2556, 2576, 2577, 2578, 2579, 2580, 2581, 2582, 2583] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk24, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk24_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2549_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2549 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2549_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2550_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2550 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2550_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2551_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2551 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2551_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2556_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2556 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2556_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2576_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2576 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2576_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2577_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2577 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2577_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2578_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2578 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2578_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2579_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2579 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2579_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2580_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2580 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2580_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2581_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2581 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2581_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2582_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2582 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2582_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2583_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2583 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2583_sub
end ProofLab.Erdos1011N41

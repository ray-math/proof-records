import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2535 : Erdos1011Row := ⟨[(59, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2537 : Erdos1011Row := ⟨[(68, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2538 : Erdos1011Row := ⟨[(69, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2539 : Erdos1011Row := ⟨[(78, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2540 : Erdos1011Row := ⟨[(79, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2546 : Erdos1011Row := ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2547 : Erdos1011Row := ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2550 : Erdos1011Row := ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2551 : Erdos1011Row := ⟨[(59, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2553 : Erdos1011Row := ⟨[(68, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2554 : Erdos1011Row := ⟨[(69, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2555 : Erdos1011Row := ⟨[(78, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2535,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2537,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2538,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2539,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2540,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2546,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2547,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2550,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2551,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2553,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2554,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2555]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2535, 2537, 2538, 2539, 2540, 2546, 2547, 2550, 2551, 2553, 2554, 2555] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2535_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2535 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2535_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2537_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2537 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2537_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2538_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2538 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2538_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2539_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2539 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2539_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2540_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2540 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2540_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2546_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2546 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2546_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2547_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2547 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2547_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2550_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2550 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2550_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2551_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2551 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2551_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2553_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2553 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2553_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2554_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2554 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2554_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2555_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2555 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2555_sub
end ProofLab.Erdos1011N41

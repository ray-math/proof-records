import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2513 : Erdos1011Row := ⟨[(79, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2519 : Erdos1011Row := ⟨[(28, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2520 : Erdos1011Row := ⟨[(29, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2521 : Erdos1011Row := ⟨[(46, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2522 : Erdos1011Row := ⟨[(47, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2523 : Erdos1011Row := ⟨[(48, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2524 : Erdos1011Row := ⟨[(49, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2526 : Erdos1011Row := ⟨[(68, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2527 : Erdos1011Row := ⟨[(69, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2528 : Erdos1011Row := ⟨[(78, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2529 : Erdos1011Row := ⟨[(79, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2534 : Erdos1011Row := ⟨[(58, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2513,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2519,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2520,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2521,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2522,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2523,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2524,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2526,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2527,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2528,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2529,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2534]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2513, 2519, 2520, 2521, 2522, 2523, 2524, 2526, 2527, 2528, 2529, 2534] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2513_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2513 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2513_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2519_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2519 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2519_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2520_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2520 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2520_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2521_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2521 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2521_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2522_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2522 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2522_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2523_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2523 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2523_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2524_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2524 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2524_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2526_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2526 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2526_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2527_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2527 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2527_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2528_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2528 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2528_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2529_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2529 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2529_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2534_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2534 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2534_sub
end ProofLab.Erdos1011N41

import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2315 : Erdos1011Row := ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2318 : Erdos1011Row := ⟨[(8, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2319 : Erdos1011Row := ⟨[(9, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2320 : Erdos1011Row := ⟨[(35, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2321 : Erdos1011Row := ⟨[(37, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2322 : Erdos1011Row := ⟨[(38, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2323 : Erdos1011Row := ⟨[(39, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2326 : Erdos1011Row := ⟨[(59, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2327 : Erdos1011Row := ⟨[(78, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2328 : Erdos1011Row := ⟨[(79, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2332 : Erdos1011Row := ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2333 : Erdos1011Row := ⟨[(17, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2315,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2318,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2319,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2320,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2321,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2322,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2323,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2326,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2327,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2328,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2332,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2333]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2315, 2318, 2319, 2320, 2321, 2322, 2323, 2326, 2327, 2328, 2332, 2333] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2315_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2315 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2315_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2318_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2318 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2318_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2319_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2319 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2319_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2320_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2320 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2320_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2321_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2321 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2321_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2322_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2322 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2322_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2323_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2323 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2323_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2326_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2326 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2326_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2327_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2327 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2327_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2328_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2328 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2328_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2332_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2332 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2332_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2333_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2333 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2333_sub
end ProofLab.Erdos1011N41

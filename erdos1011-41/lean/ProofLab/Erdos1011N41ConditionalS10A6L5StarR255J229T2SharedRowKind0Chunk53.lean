import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1439 : Erdos1011Row := ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1443 : Erdos1011Row := ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1445 : Erdos1011Row := ⟨[(59, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1446 : Erdos1011Row := ⟨[(79, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1449 : Erdos1011Row := ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1459 : Erdos1011Row := ⟨[(59, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1460 : Erdos1011Row := ⟨[(79, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1465 : Erdos1011Row := ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1468 : Erdos1011Row := ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1470 : Erdos1011Row := ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1471 : Erdos1011Row := ⟨[(79, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1473 : Erdos1011Row := ⟨[(35, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1439,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1443,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1445,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1446,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1449,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1459,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1460,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1465,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1468,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1470,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1471,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1473]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1439, 1443, 1445, 1446, 1449, 1459, 1460, 1465, 1468, 1470, 1471, 1473] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1439_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1439 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1439_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1443_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1443 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1443_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1445_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1445 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1445_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1446_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1446 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1446_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1449_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1449 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1449_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1459_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1459 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1459_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1460_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1460 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1460_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1465_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1465 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1465_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1468_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1468 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1468_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1470_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1470 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1470_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1471_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1471 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1471_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1473_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1473 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1473_sub
end ProofLab.Erdos1011N41

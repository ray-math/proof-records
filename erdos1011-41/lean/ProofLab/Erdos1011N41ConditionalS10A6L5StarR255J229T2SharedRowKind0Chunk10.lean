import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row360 : Erdos1011Row := ⟨[(45, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row361 : Erdos1011Row := ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row370 : Erdos1011Row := ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row371 : Erdos1011Row := ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row385 : Erdos1011Row := ⟨[(36, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row386 : Erdos1011Row := ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row389 : Erdos1011Row := ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row392 : Erdos1011Row := ⟨[(36, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row393 : Erdos1011Row := ⟨[(37, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row397 : Erdos1011Row := ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row398 : Erdos1011Row := ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row399 : Erdos1011Row := ⟨[(36, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row360,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row361,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row370,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row371,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row385,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row386,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row389,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row392,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row393,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row397,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row398,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row399]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [360, 361, 370, 371, 385, 386, 389, 392, 393, 397, 398, 399] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row360_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row360 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row360_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row361_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row361 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row361_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row370_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row370 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row370_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row371_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row371 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row371_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row385_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row385 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row385_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row386_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row386 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row386_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row389_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row389 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row389_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row392_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row392 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row392_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row393_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row393 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row393_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row397_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row397 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row397_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row398_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row398 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row398_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row399_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row399 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row399_sub
end ProofLab.Erdos1011N41

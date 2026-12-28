import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row626 : Erdos1011Row := ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row628 : Erdos1011Row := ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row630 : Erdos1011Row := ⟨[(8, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row631 : Erdos1011Row := ⟨[(36, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row632 : Erdos1011Row := ⟨[(38, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row633 : Erdos1011Row := ⟨[(68, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row636 : Erdos1011Row := ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row638 : Erdos1011Row := ⟨[(36, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row639 : Erdos1011Row := ⟨[(38, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row640 : Erdos1011Row := ⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row642 : Erdos1011Row := ⟨[(46, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row643 : Erdos1011Row := ⟨[(48, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row626,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row628,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row630,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row631,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row632,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row633,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row636,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row638,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row639,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row640,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row642,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row643]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [626, 628, 630, 631, 632, 633, 636, 638, 639, 640, 642, 643] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row626_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row626 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row626_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row628_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row628 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row628_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row630_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row630 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row630_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row631_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row631 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row631_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row632_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row632 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row632_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row633_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row633 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row633_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row636_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row636 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row636_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row638_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row638 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row638_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row639_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row639 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row639_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row640_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row640 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row640_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row642_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row642 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row642_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row643_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row643 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row643_sub
end ProofLab.Erdos1011N41

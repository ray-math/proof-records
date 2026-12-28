import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row361 : Erdos1011Row := ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row375 : Erdos1011Row := ⟨[(36, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row376 : Erdos1011Row := ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row379 : Erdos1011Row := ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row382 : Erdos1011Row := ⟨[(36, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row383 : Erdos1011Row := ⟨[(37, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row387 : Erdos1011Row := ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row388 : Erdos1011Row := ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row389 : Erdos1011Row := ⟨[(36, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row390 : Erdos1011Row := ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row393 : Erdos1011Row := ⟨[(46, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row394 : Erdos1011Row := ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row361,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row375,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row376,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row379,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row382,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row383,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row387,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row388,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row389,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row390,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row393,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row394]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [361, 375, 376, 379, 382, 383, 387, 388, 389, 390, 393, 394] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row361_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row361 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row361_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row375_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row375 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row375_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row376_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row376 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row376_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row379_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row379 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row379_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row382_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row382 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row382_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row383_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row383 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row383_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row387_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row387 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row387_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row388_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row388 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row388_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row389_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row389 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row389_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row390_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row390 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row390_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row393_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row393 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row393_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row394_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row394 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row394_sub
end ProofLab.Erdos1011N41

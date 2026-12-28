import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row35 : Erdos1011Row := ⟨[(8, (1 : Int)), (9, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row36 : Erdos1011Row := ⟨[(13, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row38 : Erdos1011Row := ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row39 : Erdos1011Row := ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row40 : Erdos1011Row := ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row41 : Erdos1011Row := ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row49 : Erdos1011Row := ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row50 : Erdos1011Row := ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row51 : Erdos1011Row := ⟨[(14, (1 : Int)), (17, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row54 : Erdos1011Row := ⟨[(15, (1 : Int)), (16, (1 : Int)), (56, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row56 : Erdos1011Row := ⟨[(15, (1 : Int)), (18, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row58 : Erdos1011Row := ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row35,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row36,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row38,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row39,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row40,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row41,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row49,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row50,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row51,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row54,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row56,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row58]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [35, 36, 38, 39, 40, 41, 49, 50, 51, 54, 56, 58] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row35_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row35 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row35_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row36_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row36 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row36_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row38_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row38 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row38_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row39_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row39 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row39_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row40_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row40 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row40_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row41_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row41 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row41_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row49_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row49 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row49_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row50_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row50 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row50_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row51_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row51 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row51_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row54_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row54 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row54_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row56_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row56 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row56_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row58_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row58 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row58_sub
end ProofLab.Erdos1011N41

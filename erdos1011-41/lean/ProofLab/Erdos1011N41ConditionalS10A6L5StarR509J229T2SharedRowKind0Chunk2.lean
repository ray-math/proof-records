import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row59 : Erdos1011Row := ⟨[(16, (1 : Int)), (18, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row61 : Erdos1011Row := ⟨[(17, (1 : Int)), (18, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row64 : Erdos1011Row := ⟨[(24, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row68 : Erdos1011Row := ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row69 : Erdos1011Row := ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row73 : Erdos1011Row := ⟨[(24, (1 : Int)), (28, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row77 : Erdos1011Row := ⟨[(25, (1 : Int)), (28, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row85 : Erdos1011Row := ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row86 : Erdos1011Row := ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row87 : Erdos1011Row := ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row95 : Erdos1011Row := ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row102 : Erdos1011Row := ⟨[(45, (1 : Int)), (48, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row59,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row61,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row64,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row68,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row69,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row73,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row77,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row85,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row86,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row87,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row95,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row102]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [59, 61, 64, 68, 69, 73, 77, 85, 86, 87, 95, 102] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row59_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row59 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row59_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row61_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row61 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row61_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row64_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row64 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row64_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row68_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row68 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row68_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row69_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row69 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row69_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row73_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row73 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row73_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row77_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row77 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row77_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row85_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row85 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row85_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row86_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row86 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row86_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row87_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row87 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row87_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row95_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row95 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row95_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row102_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row102 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row102_sub
end ProofLab.Erdos1011N41

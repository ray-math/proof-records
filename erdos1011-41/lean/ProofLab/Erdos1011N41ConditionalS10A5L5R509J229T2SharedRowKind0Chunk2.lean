import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row51 : Erdos1011Row := ⟨[(14, (1 : Int)), (17, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row56 : Erdos1011Row := ⟨[(15, (1 : Int)), (18, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row59 : Erdos1011Row := ⟨[(16, (1 : Int)), (18, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row61 : Erdos1011Row := ⟨[(17, (1 : Int)), (18, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row64 : Erdos1011Row := ⟨[(24, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row68 : Erdos1011Row := ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row69 : Erdos1011Row := ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row77 : Erdos1011Row := ⟨[(25, (1 : Int)), (28, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row80 : Erdos1011Row := ⟨[(26, (1 : Int)), (28, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row82 : Erdos1011Row := ⟨[(27, (1 : Int)), (28, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row84 : Erdos1011Row := ⟨[(28, (1 : Int)), (29, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row85 : Erdos1011Row := ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row51,n41SharedConditionalS10A5L5R509J229T2Kind0Row56,n41SharedConditionalS10A5L5R509J229T2Kind0Row59,n41SharedConditionalS10A5L5R509J229T2Kind0Row61,n41SharedConditionalS10A5L5R509J229T2Kind0Row64,n41SharedConditionalS10A5L5R509J229T2Kind0Row68,n41SharedConditionalS10A5L5R509J229T2Kind0Row69,n41SharedConditionalS10A5L5R509J229T2Kind0Row77,n41SharedConditionalS10A5L5R509J229T2Kind0Row80,n41SharedConditionalS10A5L5R509J229T2Kind0Row82,n41SharedConditionalS10A5L5R509J229T2Kind0Row84,n41SharedConditionalS10A5L5R509J229T2Kind0Row85]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [51, 56, 59, 61, 64, 68, 69, 77, 80, 82, 84, 85] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row51_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row51 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row51_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row56_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row56 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row56_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row59_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row59 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row59_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row61_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row61 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row61_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row64_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row64 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row64_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row68_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row68 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row68_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row69_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row69 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row69_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row77_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row77 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row77_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row80_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row80 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row80_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row82_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row82 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row82_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row84_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row84 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row84_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row85_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row85 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row85_sub
end ProofLab.Erdos1011N41

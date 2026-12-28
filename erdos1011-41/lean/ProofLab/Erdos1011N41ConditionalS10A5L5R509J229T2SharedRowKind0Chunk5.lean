import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row186 : Erdos1011Row := ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row191 : Erdos1011Row := ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row192 : Erdos1011Row := ⟨[(45, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row211 : Erdos1011Row := ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row213 : Erdos1011Row := ⟨[(36, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row216 : Erdos1011Row := ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row217 : Erdos1011Row := ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row222 : Erdos1011Row := ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row223 : Erdos1011Row := ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row227 : Erdos1011Row := ⟨[(46, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row235 : Erdos1011Row := ⟨[(15, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row236 : Erdos1011Row := ⟨[(16, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row186,n41SharedConditionalS10A5L5R509J229T2Kind0Row191,n41SharedConditionalS10A5L5R509J229T2Kind0Row192,n41SharedConditionalS10A5L5R509J229T2Kind0Row211,n41SharedConditionalS10A5L5R509J229T2Kind0Row213,n41SharedConditionalS10A5L5R509J229T2Kind0Row216,n41SharedConditionalS10A5L5R509J229T2Kind0Row217,n41SharedConditionalS10A5L5R509J229T2Kind0Row222,n41SharedConditionalS10A5L5R509J229T2Kind0Row223,n41SharedConditionalS10A5L5R509J229T2Kind0Row227,n41SharedConditionalS10A5L5R509J229T2Kind0Row235,n41SharedConditionalS10A5L5R509J229T2Kind0Row236]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [186, 191, 192, 211, 213, 216, 217, 222, 223, 227, 235, 236] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row186_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row186 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row186_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row191_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row191 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row191_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row192_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row192 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row192_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row211_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row211 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row211_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row213_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row213 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row213_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row216_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row216 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row216_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row217_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row217 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row217_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row222_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row222 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row222_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row223_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row223 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row223_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row227_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row227 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row227_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row235_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row235 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row235_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row236_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row236 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row236_sub
end ProofLab.Erdos1011N41

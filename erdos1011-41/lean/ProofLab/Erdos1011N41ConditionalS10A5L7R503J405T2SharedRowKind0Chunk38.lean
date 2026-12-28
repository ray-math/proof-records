import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row987 : Erdos1011Row := ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row989 : Erdos1011Row := ⟨[(9, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row992 : Erdos1011Row := ⟨[(89, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row995 : Erdos1011Row := ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row997 : Erdos1011Row := ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row999 : Erdos1011Row := ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1003 : Erdos1011Row := ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1007 : Erdos1011Row := ⟨[(9, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1009 : Erdos1011Row := ⟨[(49, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1010 : Erdos1011Row := ⟨[(89, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1012 : Erdos1011Row := ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1013 : Erdos1011Row := ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row987,n41SharedConditionalS10A5L7R503J405T2Kind0Row989,n41SharedConditionalS10A5L7R503J405T2Kind0Row992,n41SharedConditionalS10A5L7R503J405T2Kind0Row995,n41SharedConditionalS10A5L7R503J405T2Kind0Row997,n41SharedConditionalS10A5L7R503J405T2Kind0Row999,n41SharedConditionalS10A5L7R503J405T2Kind0Row1003,n41SharedConditionalS10A5L7R503J405T2Kind0Row1007,n41SharedConditionalS10A5L7R503J405T2Kind0Row1009,n41SharedConditionalS10A5L7R503J405T2Kind0Row1010,n41SharedConditionalS10A5L7R503J405T2Kind0Row1012,n41SharedConditionalS10A5L7R503J405T2Kind0Row1013]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [987, 989, 992, 995, 997, 999, 1003, 1007, 1009, 1010, 1012, 1013] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row987_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row987 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row987_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row989_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row989 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row989_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row992_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row992 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row992_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row995_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row995 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row995_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row997_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row997 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row997_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row999_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row999 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row999_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1003_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1003 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1003_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1007_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1007 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1007_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1009_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1009 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1009_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1010_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1010 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1010_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1012_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1012 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1012_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1013_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1013 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1013_sub
end ProofLab.Erdos1011N41

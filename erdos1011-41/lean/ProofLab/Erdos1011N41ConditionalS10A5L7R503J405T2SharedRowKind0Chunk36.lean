import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row942 : Erdos1011Row := ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row946 : Erdos1011Row := ⟨[(49, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row947 : Erdos1011Row := ⟨[(67, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row948 : Erdos1011Row := ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row949 : Erdos1011Row := ⟨[(79, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row952 : Erdos1011Row := ⟨[(26, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row954 : Erdos1011Row := ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row957 : Erdos1011Row := ⟨[(49, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row958 : Erdos1011Row := ⟨[(67, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row959 : Erdos1011Row := ⟨[(69, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row960 : Erdos1011Row := ⟨[(79, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row961 : Erdos1011Row := ⟨[(868, (1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row942,n41SharedConditionalS10A5L7R503J405T2Kind0Row946,n41SharedConditionalS10A5L7R503J405T2Kind0Row947,n41SharedConditionalS10A5L7R503J405T2Kind0Row948,n41SharedConditionalS10A5L7R503J405T2Kind0Row949,n41SharedConditionalS10A5L7R503J405T2Kind0Row952,n41SharedConditionalS10A5L7R503J405T2Kind0Row954,n41SharedConditionalS10A5L7R503J405T2Kind0Row957,n41SharedConditionalS10A5L7R503J405T2Kind0Row958,n41SharedConditionalS10A5L7R503J405T2Kind0Row959,n41SharedConditionalS10A5L7R503J405T2Kind0Row960,n41SharedConditionalS10A5L7R503J405T2Kind0Row961]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [942, 946, 947, 948, 949, 952, 954, 957, 958, 959, 960, 961] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row942_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row942 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row942_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row946_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row946 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row946_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row947_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row947 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row947_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row948_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row948 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row948_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row949_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row949 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row949_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row952_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row952 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row952_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row954_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row954 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row954_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row957_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row957 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row957_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row958_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row958 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row958_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row959_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row959 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row959_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row960_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row960 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row960_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row961_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row961 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row961_sub
end ProofLab.Erdos1011N41

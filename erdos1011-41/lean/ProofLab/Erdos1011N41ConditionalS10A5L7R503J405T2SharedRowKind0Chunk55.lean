import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1606 : Erdos1011Row := ⟨[(7, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1607 : Erdos1011Row := ⟨[(8, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1609 : Erdos1011Row := ⟨[(27, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1610 : Erdos1011Row := ⟨[(28, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1611 : Erdos1011Row := ⟨[(47, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1612 : Erdos1011Row := ⟨[(48, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1613 : Erdos1011Row := ⟨[(78, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1614 : Erdos1011Row := ⟨[(6, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1606,n41SharedConditionalS10A5L7R503J405T2Kind0Row1607,n41SharedConditionalS10A5L7R503J405T2Kind0Row1609,n41SharedConditionalS10A5L7R503J405T2Kind0Row1610,n41SharedConditionalS10A5L7R503J405T2Kind0Row1611,n41SharedConditionalS10A5L7R503J405T2Kind0Row1612,n41SharedConditionalS10A5L7R503J405T2Kind0Row1613,n41SharedConditionalS10A5L7R503J405T2Kind0Row1614]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1606, 1607, 1609, 1610, 1611, 1612, 1613, 1614] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1606_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1606 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1606_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1607_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1607 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1607_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1609_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1609 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1609_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1610_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1610 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1610_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1611_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1611 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1611_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1612_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1612 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1612_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1613_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1613 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1613_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1614_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1614 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1614_sub
end ProofLab.Erdos1011N41

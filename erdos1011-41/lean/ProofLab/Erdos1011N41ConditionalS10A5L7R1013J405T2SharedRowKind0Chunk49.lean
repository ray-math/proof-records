import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1444 : Erdos1011Row := ⟨[(134, (1 : Int)), (140, (1 : Int)), (142, (3 : Int)), (166, (1 : Int)), (172, (1 : Int)), (174, (3 : Int)), (505, (2 : Int)), (614, (1 : Int)), (620, (1 : Int)), (622, (3 : Int)), (654, (2 : Int)), (686, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-26 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1605 : Erdos1011Row := ⟨[(4, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1606 : Erdos1011Row := ⟨[(7, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1607 : Erdos1011Row := ⟨[(8, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1609 : Erdos1011Row := ⟨[(27, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1610 : Erdos1011Row := ⟨[(28, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1611 : Erdos1011Row := ⟨[(47, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1612 : Erdos1011Row := ⟨[(48, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1613 : Erdos1011Row := ⟨[(78, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1614 : Erdos1011Row := ⟨[(6, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row1444,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1605,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1606,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1607,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1609,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1610,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1611,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1612,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1613,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1614]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [1444, 1605, 1606, 1607, 1609, 1610, 1611, 1612, 1613, 1614] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1444_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1444 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1444_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1605_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1605 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1605_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1606_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1606 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1606_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1607_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1607 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1607_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1609_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1609 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1609_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1610_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1610 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1610_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1611_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1611 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1611_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1612_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1612 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1612_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1613_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1613 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1613_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1614_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1614 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1614_sub
end ProofLab.Erdos1011N41

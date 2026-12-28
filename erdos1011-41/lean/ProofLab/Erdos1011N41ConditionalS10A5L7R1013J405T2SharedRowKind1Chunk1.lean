import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row31 : Erdos1011Row := ⟨[(1398, (1 : Int)), (374, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row34 : Erdos1011Row := ⟨[(1421, (1 : Int)), (397, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row35 : Erdos1011Row := ⟨[(1422, (1 : Int)), (398, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row36 : Erdos1011Row := ⟨[(1446, (1 : Int)), (422, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row37 : Erdos1011Row := ⟨[(1452, (1 : Int)), (428, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row38 : Erdos1011Row := ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row39 : Erdos1011Row := ⟨[(1462, (1 : Int)), (438, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row42 : Erdos1011Row := ⟨[(1517, (1 : Int)), (493, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row43 : Erdos1011Row := ⟨[(1518, (1 : Int)), (494, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row44 : Erdos1011Row := ⟨[(1526, (1 : Int)), (502, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row45 : Erdos1011Row := ⟨[(1542, (1 : Int)), (518, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row46 : Erdos1011Row := ⟨[(1548, (1 : Int)), (524, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind1Row31,n41SharedConditionalS10A5L7R1013J405T2Kind1Row34,n41SharedConditionalS10A5L7R1013J405T2Kind1Row35,n41SharedConditionalS10A5L7R1013J405T2Kind1Row36,n41SharedConditionalS10A5L7R1013J405T2Kind1Row37,n41SharedConditionalS10A5L7R1013J405T2Kind1Row38,n41SharedConditionalS10A5L7R1013J405T2Kind1Row39,n41SharedConditionalS10A5L7R1013J405T2Kind1Row42,n41SharedConditionalS10A5L7R1013J405T2Kind1Row43,n41SharedConditionalS10A5L7R1013J405T2Kind1Row44,n41SharedConditionalS10A5L7R1013J405T2Kind1Row45,n41SharedConditionalS10A5L7R1013J405T2Kind1Row46]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_eq : n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 7 1013 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 1013)) [31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row31_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row31 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row31_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row34_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row34 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row34_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row35_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row35 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row35_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row36_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row36 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row36_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row37_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row37 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row37_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row38_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row38 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row38_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row39_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row39 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row39_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row42_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row42 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row42_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row43_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row43 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row43_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row44_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row44 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row44_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row45_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row45 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row45_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row46_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row46 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row46_sub
end ProofLab.Erdos1011N41

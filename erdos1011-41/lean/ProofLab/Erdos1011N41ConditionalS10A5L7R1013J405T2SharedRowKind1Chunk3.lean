import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row68 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row69 : Erdos1011Row := ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row70 : Erdos1011Row := ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row71 : Erdos1011Row := ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row72 : Erdos1011Row := ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row73 : Erdos1011Row := ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row74 : Erdos1011Row := ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row75 : Erdos1011Row := ⟨[(1830, (1 : Int)), (806, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row76 : Erdos1011Row := ⟨[(1836, (1 : Int)), (812, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row77 : Erdos1011Row := ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row78 : Erdos1011Row := ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row81 : Erdos1011Row := ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind1Row68,n41SharedConditionalS10A5L7R1013J405T2Kind1Row69,n41SharedConditionalS10A5L7R1013J405T2Kind1Row70,n41SharedConditionalS10A5L7R1013J405T2Kind1Row71,n41SharedConditionalS10A5L7R1013J405T2Kind1Row72,n41SharedConditionalS10A5L7R1013J405T2Kind1Row73,n41SharedConditionalS10A5L7R1013J405T2Kind1Row74,n41SharedConditionalS10A5L7R1013J405T2Kind1Row75,n41SharedConditionalS10A5L7R1013J405T2Kind1Row76,n41SharedConditionalS10A5L7R1013J405T2Kind1Row77,n41SharedConditionalS10A5L7R1013J405T2Kind1Row78,n41SharedConditionalS10A5L7R1013J405T2Kind1Row81]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_eq : n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3 = erdos1011LPSelectRows (coverPreRows 10 7 1013 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 1013)) [68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row68_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row68 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row68_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row69_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row69 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row69_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row70_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row70 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row70_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row71_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row71 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row71_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row72_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row72 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row72_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row73_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row73 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row73_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row74_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row74 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row74_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row75_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row75 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row75_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row76_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row76 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row76_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row77_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row77 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row77_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row78_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row78 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row78_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row81_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row81 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row81_sub
end ProofLab.Erdos1011N41

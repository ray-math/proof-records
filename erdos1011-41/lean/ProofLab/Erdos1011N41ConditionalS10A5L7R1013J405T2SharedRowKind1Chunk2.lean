import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row47 : Erdos1011Row := ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row48 : Erdos1011Row := ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row49 : Erdos1011Row := ⟨[(1574, (1 : Int)), (550, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row50 : Erdos1011Row := ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row51 : Erdos1011Row := ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row52 : Erdos1011Row := ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row55 : Erdos1011Row := ⟨[(1645, (1 : Int)), (621, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row57 : Erdos1011Row := ⟨[(1654, (1 : Int)), (630, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row60 : Erdos1011Row := ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row65 : Erdos1011Row := ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row66 : Erdos1011Row := ⟨[(1766, (1 : Int)), (742, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row67 : Erdos1011Row := ⟨[(1772, (1 : Int)), (748, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind1Row47,n41SharedConditionalS10A5L7R1013J405T2Kind1Row48,n41SharedConditionalS10A5L7R1013J405T2Kind1Row49,n41SharedConditionalS10A5L7R1013J405T2Kind1Row50,n41SharedConditionalS10A5L7R1013J405T2Kind1Row51,n41SharedConditionalS10A5L7R1013J405T2Kind1Row52,n41SharedConditionalS10A5L7R1013J405T2Kind1Row55,n41SharedConditionalS10A5L7R1013J405T2Kind1Row57,n41SharedConditionalS10A5L7R1013J405T2Kind1Row60,n41SharedConditionalS10A5L7R1013J405T2Kind1Row65,n41SharedConditionalS10A5L7R1013J405T2Kind1Row66,n41SharedConditionalS10A5L7R1013J405T2Kind1Row67]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_eq : n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2 = erdos1011LPSelectRows (coverPreRows 10 7 1013 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 1013)) [47, 48, 49, 50, 51, 52, 55, 57, 60, 65, 66, 67] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row47_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row47 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row47_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row48_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row48 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row48_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row49_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row49 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row49_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row50_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row50 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row50_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row51_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row51 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row51_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row52_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row52 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row52_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row55_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row55 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row55_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row57_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row57 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row57_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row60_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row60 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row60_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row65_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row65 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row65_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row66_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row66 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row66_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row67_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row67 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row67_sub
end ProofLab.Erdos1011N41

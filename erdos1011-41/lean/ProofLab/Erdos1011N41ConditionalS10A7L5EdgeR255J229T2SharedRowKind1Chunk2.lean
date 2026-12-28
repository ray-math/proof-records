import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row58 : Erdos1011Row := ⟨[(1542, (1 : Int)), (518, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row61 : Erdos1011Row := ⟨[(1548, (1 : Int)), (524, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row62 : Erdos1011Row := ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row63 : Erdos1011Row := ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row64 : Erdos1011Row := ⟨[(1556, (1 : Int)), (532, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row65 : Erdos1011Row := ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row66 : Erdos1011Row := ⟨[(1560, (1 : Int)), (536, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row69 : Erdos1011Row := ⟨[(1574, (1 : Int)), (550, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row72 : Erdos1011Row := ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row73 : Erdos1011Row := ⟨[(1581, (1 : Int)), (557, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row74 : Erdos1011Row := ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row75 : Erdos1011Row := ⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row58,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row61,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row62,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row63,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row64,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row65,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row66,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row69,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row72,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row73,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row74,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row75]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 255)) [58, 61, 62, 63, 64, 65, 66, 69, 72, 73, 74, 75] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row58_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row58 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row58_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row61_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row61 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row61_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row62_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row62 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row62_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row63_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row63 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row63_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row64_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row64 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row64_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row65_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row65 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row65_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row66_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row66 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row66_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row69_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row69 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row69_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row72_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row72 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row72_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row73_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row73 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row73_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row74_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row74 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row74_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row75_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row75 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row75_sub
end ProofLab.Erdos1011N41

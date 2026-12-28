import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row162 : Erdos1011Row := ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row163 : Erdos1011Row := ⟨[(1844, (1 : Int)), (820, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row164 : Erdos1011Row := ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row165 : Erdos1011Row := ⟨[(1848, (1 : Int)), (824, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row168 : Erdos1011Row := ⟨[(1862, (1 : Int)), (838, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row171 : Erdos1011Row := ⟨[(1868, (1 : Int)), (844, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row172 : Erdos1011Row := ⟨[(1869, (1 : Int)), (845, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row173 : Erdos1011Row := ⟨[(1870, (1 : Int)), (846, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row174 : Erdos1011Row := ⟨[(1876, (1 : Int)), (852, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row175 : Erdos1011Row := ⟨[(1878, (1 : Int)), (854, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row176 : Erdos1011Row := ⟨[(1880, (1 : Int)), (856, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row182 : Erdos1011Row := ⟨[(1900, (1 : Int)), (876, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row162,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row163,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row164,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row165,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row168,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row171,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row172,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row173,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row174,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row175,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row176,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row182]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 255)) [162, 163, 164, 165, 168, 171, 172, 173, 174, 175, 176, 182] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row162_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row162 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row162_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row163_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row163 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row163_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row164_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row164 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row164_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row165_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row165 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row165_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row168_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row168 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row168_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row171_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row171 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row171_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row172_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row172 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row172_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row173_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row173 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row173_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row174_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row174 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row174_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row175_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row175 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row175_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row176_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row176 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row176_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row182_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row182 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row182_sub
end ProofLab.Erdos1011N41

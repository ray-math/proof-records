import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind1Row105 : Erdos1011Row := ⟨[(1688, (1 : Int)), (664, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row107 : Erdos1011Row := ⟨[(1701, (1 : Int)), (677, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row109 : Erdos1011Row := ⟨[(1704, (1 : Int)), (680, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row110 : Erdos1011Row := ⟨[(1705, (1 : Int)), (681, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row112 : Erdos1011Row := ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row113 : Erdos1011Row := ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row114 : Erdos1011Row := ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row115 : Erdos1011Row := ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row116 : Erdos1011Row := ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row117 : Erdos1011Row := ⟨[(1732, (1 : Int)), (708, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row118 : Erdos1011Row := ⟨[(1733, (1 : Int)), (709, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row119 : Erdos1011Row := ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind1Row105,n41SharedConditionalS10A5L5R255J229T2Kind1Row107,n41SharedConditionalS10A5L5R255J229T2Kind1Row109,n41SharedConditionalS10A5L5R255J229T2Kind1Row110,n41SharedConditionalS10A5L5R255J229T2Kind1Row112,n41SharedConditionalS10A5L5R255J229T2Kind1Row113,n41SharedConditionalS10A5L5R255J229T2Kind1Row114,n41SharedConditionalS10A5L5R255J229T2Kind1Row115,n41SharedConditionalS10A5L5R255J229T2Kind1Row116,n41SharedConditionalS10A5L5R255J229T2Kind1Row117,n41SharedConditionalS10A5L5R255J229T2Kind1Row118,n41SharedConditionalS10A5L5R255J229T2Kind1Row119]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_eq : n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 255)) [105, 107, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row105_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row105 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row105_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row107_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row107 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row107_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row109_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row109 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row109_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row110_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row110 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row110_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row112_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row112 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row112_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row113_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row113 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row113_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row114_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row114 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row114_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row115_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row115 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row115_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row116_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row116 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row116_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row117_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row117 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row117_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row118_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row118 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row118_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row119_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row119 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row119_sub
end ProofLab.Erdos1011N41

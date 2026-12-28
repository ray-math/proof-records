import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind1Row120 : Erdos1011Row := ⟨[(1736, (1 : Int)), (712, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row121 : Erdos1011Row := ⟨[(1737, (1 : Int)), (713, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row122 : Erdos1011Row := ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row123 : Erdos1011Row := ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row124 : Erdos1011Row := ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row125 : Erdos1011Row := ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row126 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row127 : Erdos1011Row := ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row130 : Erdos1011Row := ⟨[(1766, (1 : Int)), (742, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row134 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row135 : Erdos1011Row := ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row136 : Erdos1011Row := ⟨[(1780, (1 : Int)), (756, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind1Row120,n41SharedConditionalS10A5L5R255J229T2Kind1Row121,n41SharedConditionalS10A5L5R255J229T2Kind1Row122,n41SharedConditionalS10A5L5R255J229T2Kind1Row123,n41SharedConditionalS10A5L5R255J229T2Kind1Row124,n41SharedConditionalS10A5L5R255J229T2Kind1Row125,n41SharedConditionalS10A5L5R255J229T2Kind1Row126,n41SharedConditionalS10A5L5R255J229T2Kind1Row127,n41SharedConditionalS10A5L5R255J229T2Kind1Row130,n41SharedConditionalS10A5L5R255J229T2Kind1Row134,n41SharedConditionalS10A5L5R255J229T2Kind1Row135,n41SharedConditionalS10A5L5R255J229T2Kind1Row136]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_eq : n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 255)) [120, 121, 122, 123, 124, 125, 126, 127, 130, 134, 135, 136] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row120_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row120 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row120_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row121_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row121 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row121_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row122_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row122 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row122_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row123_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row123 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row123_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row124_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row124 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row124_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row125_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row125 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row125_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row126_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row126 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row126_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row127_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row127 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row127_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row130_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row130 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row130_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row134_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row134 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row134_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row135_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row135 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row135_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row136_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row136 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row136_sub
end ProofLab.Erdos1011N41

import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row96 : Erdos1011Row := ⟨[(1646, (1 : Int)), (622, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row98 : Erdos1011Row := ⟨[(1654, (1 : Int)), (630, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row99 : Erdos1011Row := ⟨[(1656, (1 : Int)), (632, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row101 : Erdos1011Row := ⟨[(1669, (1 : Int)), (645, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row103 : Erdos1011Row := ⟨[(1672, (1 : Int)), (648, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row104 : Erdos1011Row := ⟨[(1673, (1 : Int)), (649, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row105 : Erdos1011Row := ⟨[(1676, (1 : Int)), (652, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row106 : Erdos1011Row := ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row107 : Erdos1011Row := ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row108 : Erdos1011Row := ⟨[(1684, (1 : Int)), (660, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row109 : Erdos1011Row := ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row110 : Erdos1011Row := ⟨[(1688, (1 : Int)), (664, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind1Row96,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row98,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row99,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row101,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row103,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row104,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row105,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row106,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row107,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row108,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row109,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row110]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [96, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row96_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row96 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row96_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row98_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row98 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row98_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row99_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row99 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row99_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row101_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row101 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row101_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row103_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row103 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row103_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row104_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row104 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row104_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row105_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row105 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row105_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row106_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row106 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row106_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row107_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row107 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row107_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row108_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row108 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row108_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row109_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row109 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row109_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row110_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row110 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row110_sub
end ProofLab.Erdos1011N41

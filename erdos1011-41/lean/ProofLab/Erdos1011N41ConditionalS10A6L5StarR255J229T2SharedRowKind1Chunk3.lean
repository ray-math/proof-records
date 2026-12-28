import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row75 : Erdos1011Row := ⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row76 : Erdos1011Row := ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row77 : Erdos1011Row := ⟨[(1592, (1 : Int)), (568, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row80 : Erdos1011Row := ⟨[(1606, (1 : Int)), (582, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row83 : Erdos1011Row := ⟨[(1612, (1 : Int)), (588, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row84 : Erdos1011Row := ⟨[(1613, (1 : Int)), (589, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row85 : Erdos1011Row := ⟨[(1614, (1 : Int)), (590, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row86 : Erdos1011Row := ⟨[(1620, (1 : Int)), (596, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row87 : Erdos1011Row := ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row88 : Erdos1011Row := ⟨[(1624, (1 : Int)), (600, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row93 : Erdos1011Row := ⟨[(1641, (1 : Int)), (617, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row95 : Erdos1011Row := ⟨[(1645, (1 : Int)), (621, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind1Row75,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row76,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row77,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row80,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row83,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row84,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row85,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row86,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row87,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row88,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row93,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row95]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [75, 76, 77, 80, 83, 84, 85, 86, 87, 88, 93, 95] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row75_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row75 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row75_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row76_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row76 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row76_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row77_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row77 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row77_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row80_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row80 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row80_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row83_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row83 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row83_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row84_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row84 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row84_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row85_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row85 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row85_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row86_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row86 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row86_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row87_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row87 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row87_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row88_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row88 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row88_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row93_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row93 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row93_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row95_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row95 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row95_sub
end ProofLab.Erdos1011N41

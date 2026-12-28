import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row33 : Erdos1011Row := ⟨[(1464, (1 : Int)), (440, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row36 : Erdos1011Row := ⟨[(1478, (1 : Int)), (454, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row39 : Erdos1011Row := ⟨[(1484, (1 : Int)), (460, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row40 : Erdos1011Row := ⟨[(1485, (1 : Int)), (461, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row41 : Erdos1011Row := ⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row42 : Erdos1011Row := ⟨[(1492, (1 : Int)), (468, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row43 : Erdos1011Row := ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row44 : Erdos1011Row := ⟨[(1496, (1 : Int)), (472, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row51 : Erdos1011Row := ⟨[(1517, (1 : Int)), (493, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row52 : Erdos1011Row := ⟨[(1518, (1 : Int)), (494, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row54 : Erdos1011Row := ⟨[(1526, (1 : Int)), (502, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row55 : Erdos1011Row := ⟨[(1528, (1 : Int)), (504, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row33,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row36,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row39,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row40,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row41,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row42,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row43,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row44,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row51,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row52,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row54,n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row55]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 255)) [33, 36, 39, 40, 41, 42, 43, 44, 51, 52, 54, 55] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row33_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row33 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row33_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row36_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row36 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row36_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row39_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row39 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row39_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row40_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row40 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row40_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row41_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row41 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row41_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row42_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row42 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row42_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row43_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row43 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row43_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row44_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row44 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row44_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row51_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row51 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row51_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row52_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row52 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row52_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row54_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row54 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row54_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row55_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row55 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind1Row55_sub
end ProofLab.Erdos1011N41

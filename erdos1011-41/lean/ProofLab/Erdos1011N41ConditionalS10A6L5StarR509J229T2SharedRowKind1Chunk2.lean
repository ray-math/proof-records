import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row42 : Erdos1011Row := ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row44 : Erdos1011Row := ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row45 : Erdos1011Row := ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row47 : Erdos1011Row := ⟨[(1614, (1 : Int)), (590, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row48 : Erdos1011Row := ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row62 : Erdos1011Row := ⟨[(1670, (1 : Int)), (646, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row66 : Erdos1011Row := ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row67 : Erdos1011Row := ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row69 : Erdos1011Row := ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row70 : Erdos1011Row := ⟨[(1688, (1 : Int)), (664, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row73 : Erdos1011Row := ⟨[(1702, (1 : Int)), (678, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row77 : Erdos1011Row := ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind1Row42,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row44,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row45,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row47,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row48,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row62,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row66,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row67,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row69,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row70,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row73,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row77]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [42, 44, 45, 47, 48, 62, 66, 67, 69, 70, 73, 77] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row42_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row42 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row42_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row44_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row44 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row44_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row45_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row45 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row45_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row47_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row47 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row47_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row48_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row48 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row48_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row62_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row62 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row62_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row66_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row66 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row66_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row67_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row67 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row67_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row69_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row69 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row69_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row70_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row70 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row70_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row73_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row73 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row73_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row77_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row77 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row77_sub
end ProofLab.Erdos1011N41

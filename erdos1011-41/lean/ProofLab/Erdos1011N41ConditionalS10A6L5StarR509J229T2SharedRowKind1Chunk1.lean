import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row21 : Erdos1011Row := ⟨[(1334, (1 : Int)), (310, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row23 : Erdos1011Row := ⟨[(1358, (1 : Int)), (334, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row24 : Erdos1011Row := ⟨[(1366, (1 : Int)), (342, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row29 : Erdos1011Row := ⟨[(1422, (1 : Int)), (398, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row30 : Erdos1011Row := ⟨[(1430, (1 : Int)), (406, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row32 : Erdos1011Row := ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row33 : Erdos1011Row := ⟨[(1462, (1 : Int)), (438, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row35 : Erdos1011Row := ⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row36 : Erdos1011Row := ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row38 : Erdos1011Row := ⟨[(1518, (1 : Int)), (494, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row39 : Erdos1011Row := ⟨[(1526, (1 : Int)), (502, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row41 : Erdos1011Row := ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind1Row21,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row23,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row24,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row29,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row30,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row32,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row33,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row35,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row36,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row38,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row39,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row41]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [21, 23, 24, 29, 30, 32, 33, 35, 36, 38, 39, 41] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row21_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row21 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row21_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row23_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row23 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row23_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row24_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row24 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row24_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row29_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row29 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row29_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row30_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row30 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row30_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row32_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row32 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row32_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row33_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row33 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row33_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row35_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row35 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row35_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row36_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row36 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row36_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row38_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row38 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row38_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row39_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row39 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row39_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row41_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row41 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row41_sub
end ProofLab.Erdos1011N41

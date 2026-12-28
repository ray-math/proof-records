import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row172 : Erdos1011Row := ⟨[(1990, (1 : Int)), (966, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row173 : Erdos1011Row := ⟨[(1992, (1 : Int)), (968, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row174 : Erdos1011Row := ⟨[(1993, (1 : Int)), (969, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row175 : Erdos1011Row := ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row176 : Erdos1011Row := ⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row177 : Erdos1011Row := ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row178 : Erdos1011Row := ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row179 : Erdos1011Row := ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row180 : Erdos1011Row := ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row182 : Erdos1011Row := ⟨[(2021, (1 : Int)), (997, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row183 : Erdos1011Row := ⟨[(2022, (1 : Int)), (998, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Row184 : Erdos1011Row := ⟨[(2024, (1 : Int)), (1000, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind1Row172,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row173,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row174,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row175,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row176,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row177,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row178,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row179,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row180,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row182,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row183,n41SharedConditionalS10A6L5StarR509J229T2Kind1Row184]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8 = erdos1011LPSelectRows (coverPreRows 10 5 509 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 509)) [172, 173, 174, 175, 176, 177, 178, 179, 180, 182, 183, 184] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row172_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row172 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row172_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row173_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row173 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row173_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row174_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row174 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row174_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row175_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row175 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row175_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row176_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row176 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row176_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row177_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row177 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row177_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row178_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row178 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row178_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row179_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row179 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row179_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row180_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row180 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row180_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row182_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row182 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row182_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row183_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row183 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row183_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind1Row184_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind1Row184 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind1Row184_sub
end ProofLab.Erdos1011N41

import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind1Row163 : Erdos1011Row := ⟨[(1862, (1 : Int)), (838, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row164 : Erdos1011Row := ⟨[(1864, (1 : Int)), (840, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row165 : Erdos1011Row := ⟨[(1868, (1 : Int)), (844, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row166 : Erdos1011Row := ⟨[(1876, (1 : Int)), (852, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row168 : Erdos1011Row := ⟨[(1893, (1 : Int)), (869, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row170 : Erdos1011Row := ⟨[(1896, (1 : Int)), (872, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row171 : Erdos1011Row := ⟨[(1897, (1 : Int)), (873, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row173 : Erdos1011Row := ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row177 : Erdos1011Row := ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row178 : Erdos1011Row := ⟨[(1924, (1 : Int)), (900, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row179 : Erdos1011Row := ⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind1Row180 : Erdos1011Row := ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind1Row163,n41SharedConditionalS10A5L5R255J229T2Kind1Row164,n41SharedConditionalS10A5L5R255J229T2Kind1Row165,n41SharedConditionalS10A5L5R255J229T2Kind1Row166,n41SharedConditionalS10A5L5R255J229T2Kind1Row168,n41SharedConditionalS10A5L5R255J229T2Kind1Row170,n41SharedConditionalS10A5L5R255J229T2Kind1Row171,n41SharedConditionalS10A5L5R255J229T2Kind1Row173,n41SharedConditionalS10A5L5R255J229T2Kind1Row177,n41SharedConditionalS10A5L5R255J229T2Kind1Row178,n41SharedConditionalS10A5L5R255J229T2Kind1Row179,n41SharedConditionalS10A5L5R255J229T2Kind1Row180]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_eq : n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 255)) [163, 164, 165, 166, 168, 170, 171, 173, 177, 178, 179, 180] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row163_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row163 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row163_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row164_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row164 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row164_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row165_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row165 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row165_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row166_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row166 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row166_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row168_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row168 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row168_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row170_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row170 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row170_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row171_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row171 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row171_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row173_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row173 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row173_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row177_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row177 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row177_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row178_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row178 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row178_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row179_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row179 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row179_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind1Row180_sub : n41SharedConditionalS10A5L5R255J229T2Kind1Row180 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind1Row180_sub
end ProofLab.Erdos1011N41

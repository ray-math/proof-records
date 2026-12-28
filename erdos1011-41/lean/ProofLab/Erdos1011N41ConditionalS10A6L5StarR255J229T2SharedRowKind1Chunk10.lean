import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row176 : Erdos1011Row := ⟨[(1880, (1 : Int)), (856, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row178 : Erdos1011Row := ⟨[(1893, (1 : Int)), (869, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row181 : Erdos1011Row := ⟨[(1897, (1 : Int)), (873, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row182 : Erdos1011Row := ⟨[(1900, (1 : Int)), (876, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row183 : Erdos1011Row := ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row184 : Erdos1011Row := ⟨[(1902, (1 : Int)), (878, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row185 : Erdos1011Row := ⟨[(1908, (1 : Int)), (884, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row186 : Erdos1011Row := ⟨[(1910, (1 : Int)), (886, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row187 : Erdos1011Row := ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row189 : Erdos1011Row := ⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row190 : Erdos1011Row := ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Row191 : Erdos1011Row := ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind1Row176,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row178,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row181,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row182,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row183,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row184,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row185,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row186,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row187,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row189,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row190,n41SharedConditionalS10A6L5StarR255J229T2Kind1Row191]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10 = erdos1011LPSelectRows (coverPreRows 10 5 255 2 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [176, 178, 181, 182, 183, 184, 185, 186, 187, 189, 190, 191] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row176_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row176 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row176_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row178_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row178 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row178_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row181_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row181 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row181_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row182_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row182 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row182_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row183_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row183 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row183_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row184_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row184 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row184_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row185_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row185 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row185_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row186_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row186 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row186_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row187_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row187 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row187_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row189_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row189 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row189_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row190_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row190 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row190_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind1Row191_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind1Row191 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind1Row191_sub
end ProofLab.Erdos1011N41

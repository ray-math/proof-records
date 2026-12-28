import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2016 : Erdos1011Row := ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2021 : Erdos1011Row := ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2022 : Erdos1011Row := ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2024 : Erdos1011Row := ⟨[(58, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2025 : Erdos1011Row := ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2026 : Erdos1011Row := ⟨[(68, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2027 : Erdos1011Row := ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2030 : Erdos1011Row := ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2031 : Erdos1011Row := ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2036 : Erdos1011Row := ⟨[(59, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2038 : Erdos1011Row := ⟨[(69, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2043 : Erdos1011Row := ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2016,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2021,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2022,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2024,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2025,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2026,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2027,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2030,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2031,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2036,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2038,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2043]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2016, 2021, 2022, 2024, 2025, 2026, 2027, 2030, 2031, 2036, 2038, 2043] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2016_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2016 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2016_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2021_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2021 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2021_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2022_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2022 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2022_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2024_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2024 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2024_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2025_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2025 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2025_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2026_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2026 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2026_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2027_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2027 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2027_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2030_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2030 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2030_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2031_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2031 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2031_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2036_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2036 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2036_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2038_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2038 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2038_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2043_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2043 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2043_sub
end ProofLab.Erdos1011N41

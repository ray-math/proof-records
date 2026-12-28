import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row176 : Erdos1011Row := ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row180 : Erdos1011Row := ⟨[(14, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row181 : Erdos1011Row := ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row182 : Erdos1011Row := ⟨[(45, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row186 : Erdos1011Row := ⟨[(45, (1 : Int)), (152, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row201 : Erdos1011Row := ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row203 : Erdos1011Row := ⟨[(36, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row206 : Erdos1011Row := ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row207 : Erdos1011Row := ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row211 : Erdos1011Row := ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row212 : Erdos1011Row := ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row213 : Erdos1011Row := ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row176,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row180,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row181,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row182,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row186,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row201,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row203,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row206,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row207,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row211,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row212,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row213]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [176, 180, 181, 182, 186, 201, 203, 206, 207, 211, 212, 213] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row176_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row176 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row176_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row180_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row180 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row180_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row181_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row181 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row181_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row182_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row182 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row182_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row186_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row186 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row186_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row201_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row201 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row201_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row203_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row203 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row203_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row206_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row206 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row206_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row207_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row207 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row207_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row211_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row211 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row211_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row212_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row212 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row212_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row213_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row213 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row213_sub
end ProofLab.Erdos1011N41

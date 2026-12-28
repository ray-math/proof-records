import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row644 : Erdos1011Row := ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row646 : Erdos1011Row := ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row647 : Erdos1011Row := ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row649 : Erdos1011Row := ⟨[(46, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row650 : Erdos1011Row := ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row655 : Erdos1011Row := ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row656 : Erdos1011Row := ⟨[(46, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row657 : Erdos1011Row := ⟨[(48, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row658 : Erdos1011Row := ⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row666 : Erdos1011Row := ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row672 : Erdos1011Row := ⟨[(16, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row688 : Erdos1011Row := ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row644,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row646,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row647,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row649,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row650,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row655,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row656,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row657,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row658,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row666,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row672,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row688]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [644, 646, 647, 649, 650, 655, 656, 657, 658, 666, 672, 688] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row644_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row644 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row644_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row646_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row646 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row646_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row647_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row647 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row647_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row649_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row649 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row649_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row650_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row650 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row650_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row655_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row655 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row655_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row656_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row656 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row656_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row657_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row657 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row657_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row658_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row658 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row658_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row666_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row666 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row666_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row672_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row672 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row672_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row688_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row688 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row688_sub
end ProofLab.Erdos1011N41

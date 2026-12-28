import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1706 : Erdos1011Row := ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1707 : Erdos1011Row := ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1710 : Erdos1011Row := ⟨[(35, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1713 : Erdos1011Row := ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1714 : Erdos1011Row := ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1717 : Erdos1011Row := ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1719 : Erdos1011Row := ⟨[(8, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1720 : Erdos1011Row := ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1721 : Erdos1011Row := ⟨[(35, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1725 : Erdos1011Row := ⟨[(59, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1729 : Erdos1011Row := ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1732 : Erdos1011Row := ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1706,n41SharedConditionalS10A5L5R255J229T2Kind0Row1707,n41SharedConditionalS10A5L5R255J229T2Kind0Row1710,n41SharedConditionalS10A5L5R255J229T2Kind0Row1713,n41SharedConditionalS10A5L5R255J229T2Kind0Row1714,n41SharedConditionalS10A5L5R255J229T2Kind0Row1717,n41SharedConditionalS10A5L5R255J229T2Kind0Row1719,n41SharedConditionalS10A5L5R255J229T2Kind0Row1720,n41SharedConditionalS10A5L5R255J229T2Kind0Row1721,n41SharedConditionalS10A5L5R255J229T2Kind0Row1725,n41SharedConditionalS10A5L5R255J229T2Kind0Row1729,n41SharedConditionalS10A5L5R255J229T2Kind0Row1732]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1706, 1707, 1710, 1713, 1714, 1717, 1719, 1720, 1721, 1725, 1729, 1732] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1706_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1706 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1706_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1707_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1707 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1707_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1710_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1710 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1710_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1713_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1713 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1713_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1714_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1714 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1714_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1717_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1717 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1717_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1719_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1719 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1719_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1720_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1720 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1720_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1721_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1721 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1721_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1725_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1725 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1725_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1729_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1729 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1729_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1732_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1732 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1732_sub
end ProofLab.Erdos1011N41

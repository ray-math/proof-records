import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1688 : Erdos1011Row := ⟨[(36, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1689 : Erdos1011Row := ⟨[(37, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1690 : Erdos1011Row := ⟨[(39, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1699 : Erdos1011Row := ⟨[(15, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1700 : Erdos1011Row := ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1701 : Erdos1011Row := ⟨[(17, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1703 : Erdos1011Row := ⟨[(35, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1704 : Erdos1011Row := ⟨[(36, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1705 : Erdos1011Row := ⟨[(37, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1706 : Erdos1011Row := ⟨[(39, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1714 : Erdos1011Row := ⟨[(45, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1715 : Erdos1011Row := ⟨[(46, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1688,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1689,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1690,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1699,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1700,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1701,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1703,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1704,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1705,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1706,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1714,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1715]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1688, 1689, 1690, 1699, 1700, 1701, 1703, 1704, 1705, 1706, 1714, 1715] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1688_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1688 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1688_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1689_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1689 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1689_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1690_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1690 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1690_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1699_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1699 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1699_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1700_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1700 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1700_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1701_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1701 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1701_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1703_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1703 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1703_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1704_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1704 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1704_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1705_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1705 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1705_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1706_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1706 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1706_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1714_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1714 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1714_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1715_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1715 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1715_sub
end ProofLab.Erdos1011N41

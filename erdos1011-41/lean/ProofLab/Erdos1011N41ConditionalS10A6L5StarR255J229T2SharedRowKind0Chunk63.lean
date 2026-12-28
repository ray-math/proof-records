import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1699 : Erdos1011Row := ⟨[(37, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1700 : Erdos1011Row := ⟨[(39, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1703 : Erdos1011Row := ⟨[(59, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1705 : Erdos1011Row := ⟨[(69, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1706 : Erdos1011Row := ⟨[(79, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1709 : Erdos1011Row := ⟨[(15, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1710 : Erdos1011Row := ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1711 : Erdos1011Row := ⟨[(17, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1713 : Erdos1011Row := ⟨[(35, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1714 : Erdos1011Row := ⟨[(36, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1715 : Erdos1011Row := ⟨[(37, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1716 : Erdos1011Row := ⟨[(39, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1699,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1700,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1703,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1705,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1706,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1709,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1710,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1711,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1713,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1714,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1715,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1716]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1699, 1700, 1703, 1705, 1706, 1709, 1710, 1711, 1713, 1714, 1715, 1716] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1699_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1699 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1699_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1700_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1700 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1700_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1703_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1703 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1703_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1705_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1705 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1705_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1706_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1706 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1706_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1709_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1709 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1709_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1710_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1710 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1710_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1711_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1711 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1711_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1713_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1713 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1713_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1714_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1714 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1714_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1715_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1715 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1715_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1716_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1716 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1716_sub
end ProofLab.Erdos1011N41

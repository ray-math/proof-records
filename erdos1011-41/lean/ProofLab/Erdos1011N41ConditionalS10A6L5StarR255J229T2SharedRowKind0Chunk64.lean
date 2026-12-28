import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1719 : Erdos1011Row := ⟨[(59, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1721 : Erdos1011Row := ⟨[(69, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1722 : Erdos1011Row := ⟨[(79, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1725 : Erdos1011Row := ⟨[(46, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1726 : Erdos1011Row := ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1727 : Erdos1011Row := ⟨[(49, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1730 : Erdos1011Row := ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1732 : Erdos1011Row := ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1733 : Erdos1011Row := ⟨[(79, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1735 : Erdos1011Row := ⟨[(14, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1736 : Erdos1011Row := ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1737 : Erdos1011Row := ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1719,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1721,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1722,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1725,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1726,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1727,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1730,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1732,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1733,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1735,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1736,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1737]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1719, 1721, 1722, 1725, 1726, 1727, 1730, 1732, 1733, 1735, 1736, 1737] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1719_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1719 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1719_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1721_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1721 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1721_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1722_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1722 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1722_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1725_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1725 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1725_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1726_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1726 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1726_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1727_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1727 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1727_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1730_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1730 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1730_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1732_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1732 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1732_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1733_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1733 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1733_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1735_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1735 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1735_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1736_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1736 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1736_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1737_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1737 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1737_sub
end ProofLab.Erdos1011N41

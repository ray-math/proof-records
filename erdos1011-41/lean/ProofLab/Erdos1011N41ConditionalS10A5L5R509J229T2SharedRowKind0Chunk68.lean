import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1872 : Erdos1011Row := ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1874 : Erdos1011Row := ⟨[(58, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1875 : Erdos1011Row := ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1877 : Erdos1011Row := ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1880 : Erdos1011Row := ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1881 : Erdos1011Row := ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1885 : Erdos1011Row := ⟨[(58, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1886 : Erdos1011Row := ⟨[(59, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1887 : Erdos1011Row := ⟨[(68, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1888 : Erdos1011Row := ⟨[(69, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1893 : Erdos1011Row := ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1894 : Erdos1011Row := ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1872,n41SharedConditionalS10A5L5R509J229T2Kind0Row1874,n41SharedConditionalS10A5L5R509J229T2Kind0Row1875,n41SharedConditionalS10A5L5R509J229T2Kind0Row1877,n41SharedConditionalS10A5L5R509J229T2Kind0Row1880,n41SharedConditionalS10A5L5R509J229T2Kind0Row1881,n41SharedConditionalS10A5L5R509J229T2Kind0Row1885,n41SharedConditionalS10A5L5R509J229T2Kind0Row1886,n41SharedConditionalS10A5L5R509J229T2Kind0Row1887,n41SharedConditionalS10A5L5R509J229T2Kind0Row1888,n41SharedConditionalS10A5L5R509J229T2Kind0Row1893,n41SharedConditionalS10A5L5R509J229T2Kind0Row1894]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1872, 1874, 1875, 1877, 1880, 1881, 1885, 1886, 1887, 1888, 1893, 1894] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1872_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1872 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1872_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1874_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1874 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1874_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1875_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1875 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1875_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1877_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1877 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1877_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1880_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1880 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1880_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1881_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1881 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1881_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1885_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1885 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1885_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1886_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1886 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1886_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1887_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1887 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1887_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1888_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1888 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1888_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1893_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1893 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1893_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1894_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1894 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1894_sub
end ProofLab.Erdos1011N41

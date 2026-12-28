import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1837 : Erdos1011Row := ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1841 : Erdos1011Row := ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1844 : Erdos1011Row := ⟨[(46, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1847 : Erdos1011Row := ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1848 : Erdos1011Row := ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1853 : Erdos1011Row := ⟨[(28, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1854 : Erdos1011Row := ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1855 : Erdos1011Row := ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1858 : Erdos1011Row := ⟨[(68, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1859 : Erdos1011Row := ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1864 : Erdos1011Row := ⟨[(59, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1866 : Erdos1011Row := ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1837,n41SharedConditionalS10A5L5R255J229T2Kind0Row1841,n41SharedConditionalS10A5L5R255J229T2Kind0Row1844,n41SharedConditionalS10A5L5R255J229T2Kind0Row1847,n41SharedConditionalS10A5L5R255J229T2Kind0Row1848,n41SharedConditionalS10A5L5R255J229T2Kind0Row1853,n41SharedConditionalS10A5L5R255J229T2Kind0Row1854,n41SharedConditionalS10A5L5R255J229T2Kind0Row1855,n41SharedConditionalS10A5L5R255J229T2Kind0Row1858,n41SharedConditionalS10A5L5R255J229T2Kind0Row1859,n41SharedConditionalS10A5L5R255J229T2Kind0Row1864,n41SharedConditionalS10A5L5R255J229T2Kind0Row1866]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1837, 1841, 1844, 1847, 1848, 1853, 1854, 1855, 1858, 1859, 1864, 1866] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1837_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1837 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1837_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1841_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1841 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1841_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1844_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1844 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1844_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1847_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1847 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1847_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1848_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1848 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1848_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1853_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1853 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1853_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1854_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1854 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1854_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1855_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1855 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1855_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1858_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1858 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1858_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1859_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1859 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1859_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1864_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1864 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1864_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1866_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1866 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1866_sub
end ProofLab.Erdos1011N41

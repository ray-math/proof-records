import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1989 : Erdos1011Row := ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1992 : Erdos1011Row := ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1993 : Erdos1011Row := ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1997 : Erdos1011Row := ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2003 : Erdos1011Row := ⟨[(78, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2004 : Erdos1011Row := ⟨[(79, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2009 : Erdos1011Row := ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2010 : Erdos1011Row := ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2011 : Erdos1011Row := ⟨[(47, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2014 : Erdos1011Row := ⟨[(78, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2015 : Erdos1011Row := ⟨[(79, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2020 : Erdos1011Row := ⟨[(59, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1989,n41SharedConditionalS10A5L5R255J229T2Kind0Row1992,n41SharedConditionalS10A5L5R255J229T2Kind0Row1993,n41SharedConditionalS10A5L5R255J229T2Kind0Row1997,n41SharedConditionalS10A5L5R255J229T2Kind0Row2003,n41SharedConditionalS10A5L5R255J229T2Kind0Row2004,n41SharedConditionalS10A5L5R255J229T2Kind0Row2009,n41SharedConditionalS10A5L5R255J229T2Kind0Row2010,n41SharedConditionalS10A5L5R255J229T2Kind0Row2011,n41SharedConditionalS10A5L5R255J229T2Kind0Row2014,n41SharedConditionalS10A5L5R255J229T2Kind0Row2015,n41SharedConditionalS10A5L5R255J229T2Kind0Row2020]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1989, 1992, 1993, 1997, 2003, 2004, 2009, 2010, 2011, 2014, 2015, 2020] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1989_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1989 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1989_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1992_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1992 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1992_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1993_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1993 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1993_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1997_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1997 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1997_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2003_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2003 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2003_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2004_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2004 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2004_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2009_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2009 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2009_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2010_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2010 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2010_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2011_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2011 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2011_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2014_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2014 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2014_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2015_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2015 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2015_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2020_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2020 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2020_sub
end ProofLab.Erdos1011N41

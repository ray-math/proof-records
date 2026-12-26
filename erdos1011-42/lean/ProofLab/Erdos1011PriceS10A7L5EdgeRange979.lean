import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange979Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange979Table : List Erdos1011PriceWitness := [
  ⟨979, 1, 6, 6, 42⟩,
  ⟨979, 2, 6, 4, 42⟩,
  ⟨979, 16, 6, 4, 42⟩,
  ⟨979, 18, 4, 6, 72⟩,
  ⟨979, 64, 6, 6, 42⟩,
  ⟨979, 65, 4, 6, 72⟩,
  ⟨979, 66, 4, 6, 72⟩,
  ⟨979, 80, 4, 6, 72⟩,
  ⟨979, 82, 4, 6, 88⟩,
  ⟨979, 128, 6, 6, 42⟩,
  ⟨979, 129, 4, 6, 72⟩,
  ⟨979, 130, 4, 6, 72⟩,
  ⟨979, 144, 4, 6, 72⟩,
  ⟨979, 146, 4, 6, 88⟩,
  ⟨979, 192, 4, 6, 72⟩,
  ⟨979, 193, 4, 8, 88⟩,
  ⟨979, 194, 4, 8, 88⟩,
  ⟨979, 208, 4, 8, 88⟩,
  ⟨979, 210, 4, 8, 98⟩,
  ⟨979, 256, 6, 6, 42⟩,
  ⟨979, 257, 4, 6, 72⟩,
  ⟨979, 258, 4, 6, 72⟩,
  ⟨979, 272, 4, 6, 72⟩,
  ⟨979, 274, 4, 6, 88⟩,
  ⟨979, 320, 4, 6, 72⟩,
  ⟨979, 321, 4, 8, 88⟩,
  ⟨979, 322, 4, 8, 88⟩,
  ⟨979, 336, 4, 8, 88⟩,
  ⟨979, 338, 4, 8, 98⟩,
  ⟨979, 384, 4, 6, 72⟩,
  ⟨979, 385, 4, 8, 88⟩,
  ⟨979, 386, 4, 8, 88⟩,
  ⟨979, 400, 4, 8, 88⟩,
  ⟨979, 402, 4, 8, 98⟩,
  ⟨979, 448, 4, 8, 88⟩,
  ⟨979, 449, 4, 10, 100⟩,
  ⟨979, 450, 4, 10, 100⟩,
  ⟨979, 464, 4, 10, 100⟩,
  ⟨979, 466, 4, 10, 104⟩,
  ⟨979, 512, 6, 6, 42⟩,
  ⟨979, 513, 4, 6, 72⟩,
  ⟨979, 514, 4, 6, 72⟩,
  ⟨979, 528, 4, 6, 72⟩,
  ⟨979, 530, 4, 6, 88⟩,
  ⟨979, 576, 4, 6, 72⟩,
  ⟨979, 577, 4, 8, 88⟩,
  ⟨979, 578, 4, 8, 88⟩,
  ⟨979, 592, 4, 8, 88⟩,
  ⟨979, 594, 4, 8, 98⟩,
  ⟨979, 640, 4, 6, 72⟩,
  ⟨979, 641, 4, 8, 88⟩,
  ⟨979, 642, 4, 8, 88⟩,
  ⟨979, 656, 4, 8, 88⟩,
  ⟨979, 658, 4, 8, 98⟩,
  ⟨979, 704, 4, 8, 88⟩,
  ⟨979, 705, 4, 10, 100⟩,
  ⟨979, 706, 4, 10, 100⟩,
  ⟨979, 720, 4, 10, 100⟩,
  ⟨979, 722, 4, 10, 104⟩,
  ⟨979, 768, 4, 6, 72⟩,
  ⟨979, 769, 4, 8, 88⟩,
  ⟨979, 770, 4, 8, 88⟩,
  ⟨979, 784, 4, 8, 88⟩,
  ⟨979, 786, 4, 8, 98⟩,
  ⟨979, 832, 4, 8, 88⟩,
  ⟨979, 833, 4, 10, 100⟩,
  ⟨979, 834, 4, 10, 100⟩,
  ⟨979, 848, 4, 10, 100⟩,
  ⟨979, 850, 4, 10, 104⟩,
  ⟨979, 896, 4, 8, 88⟩,
  ⟨979, 897, 4, 10, 100⟩,
  ⟨979, 898, 4, 10, 100⟩,
  ⟨979, 912, 4, 10, 100⟩,
  ⟨979, 914, 4, 10, 104⟩,
  ⟨979, 960, 4, 10, 100⟩,
  ⟨979, 961, 2, 12, 102⟩,
  ⟨979, 962, 2, 12, 104⟩,
  ⟨979, 976, 2, 12, 104⟩,
  ⟨979, 978, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange979Keys : erdos1011PriceS10A7L5EdgeRange979Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange979Domain 979 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange979Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange979Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange979 {R J : Nat}
    (hR : 979 ≤ R ∧ R < 980) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange979Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange979Keys erdos1011PriceS10A7L5EdgeRange979Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange979

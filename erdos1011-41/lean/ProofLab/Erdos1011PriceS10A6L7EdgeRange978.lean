import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange978Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange978Table : List Erdos1011PriceWitness := [
  ⟨978, 2, 8, 4, 46⟩,
  ⟨978, 16, 8, 4, 46⟩,
  ⟨978, 18, 6, 4, 72⟩,
  ⟨978, 64, 8, 4, 44⟩,
  ⟨978, 66, 6, 4, 72⟩,
  ⟨978, 80, 6, 4, 72⟩,
  ⟨978, 82, 6, 6, 84⟩,
  ⟨978, 128, 6, 8, 46⟩,
  ⟨978, 130, 6, 8, 72⟩,
  ⟨978, 144, 6, 8, 72⟩,
  ⟨978, 146, 6, 8, 86⟩,
  ⟨978, 192, 6, 6, 72⟩,
  ⟨978, 194, 6, 8, 86⟩,
  ⟨978, 208, 6, 8, 86⟩,
  ⟨978, 210, 6, 8, 88⟩,
  ⟨978, 256, 6, 8, 46⟩,
  ⟨978, 258, 6, 8, 72⟩,
  ⟨978, 272, 6, 8, 72⟩,
  ⟨978, 274, 6, 8, 86⟩,
  ⟨978, 320, 6, 6, 72⟩,
  ⟨978, 322, 6, 8, 86⟩,
  ⟨978, 336, 6, 8, 86⟩,
  ⟨978, 338, 6, 8, 88⟩,
  ⟨978, 384, 6, 8, 72⟩,
  ⟨978, 386, 4, 8, 86⟩,
  ⟨978, 400, 4, 8, 86⟩,
  ⟨978, 402, 4, 8, 90⟩,
  ⟨978, 448, 4, 8, 86⟩,
  ⟨978, 450, 4, 8, 92⟩,
  ⟨978, 464, 4, 8, 92⟩,
  ⟨978, 466, 6, 10, 84⟩,
  ⟨978, 512, 6, 8, 46⟩,
  ⟨978, 514, 6, 8, 72⟩,
  ⟨978, 528, 6, 8, 72⟩,
  ⟨978, 530, 6, 8, 86⟩,
  ⟨978, 576, 6, 6, 72⟩,
  ⟨978, 578, 6, 8, 86⟩,
  ⟨978, 592, 6, 8, 86⟩,
  ⟨978, 594, 6, 8, 88⟩,
  ⟨978, 640, 6, 8, 72⟩,
  ⟨978, 642, 4, 8, 86⟩,
  ⟨978, 656, 4, 8, 86⟩,
  ⟨978, 658, 4, 8, 90⟩,
  ⟨978, 704, 4, 8, 86⟩,
  ⟨978, 706, 4, 8, 92⟩,
  ⟨978, 720, 4, 8, 92⟩,
  ⟨978, 722, 6, 10, 84⟩,
  ⟨978, 768, 6, 8, 72⟩,
  ⟨978, 770, 4, 8, 86⟩,
  ⟨978, 784, 4, 8, 86⟩,
  ⟨978, 786, 4, 8, 90⟩,
  ⟨978, 832, 4, 8, 86⟩,
  ⟨978, 834, 4, 8, 92⟩,
  ⟨978, 848, 4, 8, 92⟩,
  ⟨978, 850, 6, 10, 84⟩,
  ⟨978, 896, 3, 10, 73⟩,
  ⟨978, 898, 2, 10, 76⟩,
  ⟨978, 912, 2, 10, 76⟩,
  ⟨978, 914, 0, 12, 70⟩,
  ⟨978, 960, 2, 10, 76⟩,
  ⟨978, 962, 0, 12, 76⟩,
  ⟨978, 976, 0, 12, 76⟩,
  ⟨978, 978, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L7EdgeRange978Keys : erdos1011PriceS10A6L7EdgeRange978Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange978Domain 978 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange978Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange978Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange978 {R J : Nat}
    (hR : 978 ≤ R ∧ R < 979) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange978Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange978Keys erdos1011PriceS10A6L7EdgeRange978Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange978

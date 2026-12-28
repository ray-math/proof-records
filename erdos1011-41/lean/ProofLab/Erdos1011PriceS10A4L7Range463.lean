import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range463Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range463Table : List Erdos1011PriceWitness := [
  ⟨463, 1, 6, 6, 42⟩,
  ⟨463, 2, 6, 6, 42⟩,
  ⟨463, 4, 6, 6, 42⟩,
  ⟨463, 5, 4, 6, 72⟩,
  ⟨463, 8, 6, 4, 42⟩,
  ⟨463, 9, 4, 6, 72⟩,
  ⟨463, 10, 4, 6, 72⟩,
  ⟨463, 64, 6, 4, 42⟩,
  ⟨463, 66, 4, 6, 72⟩,
  ⟨463, 68, 4, 6, 72⟩,
  ⟨463, 72, 4, 6, 72⟩,
  ⟨463, 74, 4, 6, 88⟩,
  ⟨463, 128, 6, 6, 42⟩,
  ⟨463, 129, 4, 6, 72⟩,
  ⟨463, 130, 4, 6, 72⟩,
  ⟨463, 132, 4, 6, 72⟩,
  ⟨463, 133, 4, 8, 84⟩,
  ⟨463, 136, 4, 6, 72⟩,
  ⟨463, 137, 4, 8, 86⟩,
  ⟨463, 138, 4, 8, 86⟩,
  ⟨463, 192, 4, 6, 72⟩,
  ⟨463, 194, 4, 8, 86⟩,
  ⟨463, 196, 4, 8, 86⟩,
  ⟨463, 200, 4, 6, 88⟩,
  ⟨463, 202, 4, 8, 92⟩,
  ⟨463, 256, 6, 6, 42⟩,
  ⟨463, 257, 4, 6, 72⟩,
  ⟨463, 258, 4, 6, 72⟩,
  ⟨463, 260, 4, 6, 72⟩,
  ⟨463, 261, 4, 8, 84⟩,
  ⟨463, 264, 4, 6, 72⟩,
  ⟨463, 265, 4, 8, 86⟩,
  ⟨463, 266, 4, 8, 86⟩,
  ⟨463, 320, 4, 6, 72⟩,
  ⟨463, 322, 4, 8, 86⟩,
  ⟨463, 324, 4, 8, 86⟩,
  ⟨463, 328, 4, 6, 88⟩,
  ⟨463, 330, 4, 8, 92⟩,
  ⟨463, 384, 4, 6, 72⟩,
  ⟨463, 385, 4, 8, 84⟩,
  ⟨463, 386, 4, 8, 84⟩,
  ⟨463, 388, 4, 8, 84⟩,
  ⟨463, 389, 4, 8, 88⟩,
  ⟨463, 392, 4, 8, 86⟩,
  ⟨463, 393, 4, 8, 90⟩,
  ⟨463, 394, 4, 8, 90⟩,
  ⟨463, 448, 4, 8, 86⟩,
  ⟨463, 450, 4, 8, 90⟩,
  ⟨463, 452, 4, 8, 90⟩,
  ⟨463, 456, 4, 8, 92⟩,
  ⟨464, 16, 8, 6, 32⟩,
  ⟨464, 64, 8, 6, 32⟩,
  ⟨464, 80, 8, 8, 48⟩,
  ⟨464, 128, 8, 8, 32⟩,
  ⟨464, 144, 8, 8, 48⟩,
  ⟨464, 192, 8, 8, 48⟩,
  ⟨464, 208, 8, 8, 48⟩,
  ⟨464, 256, 8, 8, 32⟩,
  ⟨464, 272, 8, 8, 48⟩,
  ⟨464, 320, 8, 8, 48⟩,
  ⟨464, 336, 8, 8, 48⟩,
  ⟨464, 384, 6, 8, 44⟩,
  ⟨464, 400, 6, 8, 44⟩,
  ⟨464, 448, 6, 8, 44⟩,
  ⟨464, 464, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range463Keys : erdos1011PriceS10A4L7Range463Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range463Domain 463 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range463Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range463Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range463 {R J : Nat}
    (hR : 463 ≤ R ∧ R < 465) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range463Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range463Keys erdos1011PriceS10A4L7Range463Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range463
